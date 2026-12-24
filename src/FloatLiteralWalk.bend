import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./Target.bend as T
import ./Signed.bend as Z
import ./Bits.bend as B
import ./CallResult.bend as Out
import ./NumericState.bend as NS
import ./NumericChoice.bend as NC
import ./NumericBranches.bend as NX
import ./NumericWord.bend as NW
import ./LiteralTree.bend as L
import ./LiteralScalar.bend as Sc
import ./LiteralCall.bend as LC
import ./FloatTree.bend as F
import ./FloatTreeResult.bend as FR
import ./FloatLiteralTree.bend as Q
import ./FloatLiteralCall.bend as C
import ./DepthCall.bend as D

# The source of check_float_literal_tree gives the same answer as the
# optimized code. Both answers are written as one Maybe, where None is a
# failure.
# A condition that picks between two answers.
def rungs(a: Bool,b: Bool,+p: S.Policy,+v: S.Value,+w: S.Value,+x: Maybe<&2,Bool>,+y: Maybe<&2,Bool>,yes: {v == D.of(x) : S.Value},no: {w == D.of(y) : S.Value}) ->
  {S.choose(L.both(p,S.bit(a),S.bit(b)),v,w) == D.of(Bool.pick(Maybe<&2,Bool>,Bool.and(a,b),x,y)) : S.Value}:
  match a b:
    case True{} True{}: yes
    case True{} False{}: no
    case False{} _: no

def operators(a: Bool,b: Bool,c: Bool,d: Bool,e: Bool,+p: S.Policy) ->
  {L.either(p,L.either(p,L.either(p,L.either(p,S.bit(a),S.bit(b)),S.bit(c)),S.bit(d)),S.bit(e)) == S.bit(C.any(a,b,c,d,e)) : S.Value}:
  match a b c d:
    case True{} _ _ _: {==}
    case False{} True{} _ _: {==}
    case False{} False{} True{} _: {==}
    case False{} False{} False{} True{}: {==}
    case False{} False{} False{} False{}: {==}

# What a value is when the row it comes from exists.
def Reads(q: Cmp,+v: S.Value,+w: S.Value) -> Type:
  match q:
    case LT{}: {v == w : S.Value}
    case EQ{}: Unit
    case GT{}: Unit

def floats(+w: Nat,+p: S.Policy) -> {F.float(p,S.word(w)) == S.bit(C.single(w)) : S.Value}:
  FR.either(Nat.is_eq(w,10n),Nat.is_eq(w,11n))

def ranges(a: Bool,b: Bool) -> {S.choose(S.bit(a),S.bit(b),S.bit(False{})) == S.bit(Bool.pick(Bool,a,b,False{})) : S.Value}:
  match a:
    case True{}: {==}
    case False{}: {==}

def numbers(+w: Nat,+p: S.Policy) -> {Sc.whole(p,S.word(w)) == S.bit(C.integral(w)) : S.Value}:
  ranges(Cmp.is_ge(Z.compare(w,2n)),Cmp.is_le(Z.compare(w,9n)))

def spared(a: Bool,+p: S.Policy,+x: Maybe<&2,Bool>) ->
  {L.either(p,S.bit(a),D.of(x)) == D.of(Bool.pick(Maybe<&2,Bool>,a,Some{True{}},x)) : S.Value}:
  match a x:
    case True{} _: {==}
    case False{} None{}: {==}
    case False{} Some{_}: {==}

def operand(r: Maybe<&2,Nat>,+p: S.Policy,+x: Maybe<&2,Bool>) -> {L.either(p,Sc.whole(p,C.type_of(r)),D.of(x)) == D.of(C.operand(r,x)) : S.Value}:
  match r:
    case None{}: {==}
    case Some{+w}:
      %Equal.sym(S.Value,Sc.whole(p,S.word(w)),S.bit(C.integral(w)),numbers(w,p)) : {L.either(p,_,D.of(x)) == D.of(C.operand(Some{w},x)) : S.Value}
      spared(C.integral(w),p,x)

def turned(a: Bool,+v: Maybe<&2,Bool>,+w: Maybe<&2,Bool>) ->
  {S.choose(S.invert(S.bit(a)),D.of(v),D.of(w)) == D.of(Bool.pick(Maybe<&2,Bool>,a,w,v)) : S.Value}:
  match a:
    case True{}: {==}
    case False{}: {==}

def sum(z: Maybe<&2,Nat>,+p: S.Policy,+l: Maybe<&2,Bool>,+r: Maybe<&2,Nat>,+x: Maybe<&2,Bool>,+t: Maybe<&2,Nat>,+y: Maybe<&2,Bool>,+m: D.Run,+same: {D.policy(m) == p : S.Policy}) ->
  {S.choose(S.invert(F.float(p,C.type_of(z))),D.of(l),L.both(p,L.either(p,Sc.whole(p,C.type_of(r)),D.of(x)),L.either(p,Sc.whole(p,C.type_of(t)),D.of(y)))) ==
   D.of(C.operate(z,l,D.together(C.operand(r,x),C.operand(t,y)))) : S.Value}:
  match z:
    case None{}: {==}
    case Some{+w}:
      +u = C.operand(r,x)
      +v = C.operand(t,y)
      +want = D.of(C.operate(Some{w},l,D.together(u,v)))
      +f = F.float(p,S.word(w))
      %Equal.sym(S.Value,L.either(p,Sc.whole(p,C.type_of(r)),D.of(x)),D.of(u),operand(r,p,x)) :
        {S.choose(S.invert(f),D.of(l),L.both(p,_,L.either(p,Sc.whole(p,C.type_of(t)),D.of(y)))) == want : S.Value}
      %Equal.sym(S.Value,L.either(p,Sc.whole(p,C.type_of(t)),D.of(y)),D.of(v),operand(t,p,y)) :
        {S.choose(S.invert(f),D.of(l),L.both(p,D.of(u),_)) == want : S.Value}
      %Equal.sym(S.Value,f,S.bit(C.single(w)),floats(w,p)) : {S.choose(S.invert(_),D.of(l),L.both(p,D.of(u),D.of(v))) == want : S.Value}
      %same : {S.choose(S.invert(S.bit(C.single(w))),D.of(l),L.both(_,D.of(u),D.of(v))) == want : S.Value}
      %D.conjunction(u,v,m) : {S.choose(S.invert(S.bit(C.single(w))),D.of(l),_) == want : S.Value}
      turned(C.single(w),l,D.together(u,v))

# Arithmetic needs the rows of both operands.
def arithmetics(q1: Cmp,q2: Cmp,+p: S.Policy,+m: D.Run,+same: {D.policy(m) == p : S.Policy},+k1: Nat,+k2: Nat,+z: Maybe<&2,Nat>,+a1: S.Value,+a2: S.Value,
                +l: Maybe<&2,Bool>,+r: Maybe<&2,Nat>,+x: Maybe<&2,Bool>,+t: Maybe<&2,Nat>,+y: Maybe<&2,Bool>,
                one: Reads(q1,a1,C.type_of(r)),two: Reads(q2,a2,C.type_of(t))) ->
  {S.seq(S.within(Cmp.is_lt(q1),S.word(k1)),S.seq(S.within(Cmp.is_lt(q2),S.word(k2)),
     S.choose(S.invert(F.float(p,C.type_of(z))),D.of(l),L.both(p,L.either(p,Sc.whole(p,a1),D.of(x)),L.either(p,Sc.whole(p,a2),D.of(y)))))) ==
   D.of(C.ranged(q1,C.ranged(q2,C.operate(z,l,D.together(C.operand(r,x),C.operand(t,y)))))) : S.Value}:
  match q1 q2:
    case LT{} LT{}:
      +want = D.of(C.operate(z,l,D.together(C.operand(r,x),C.operand(t,y))))
      %Equal.sym(S.Value,a1,C.type_of(r),one) :
        {S.choose(S.invert(F.float(p,C.type_of(z))),D.of(l),L.both(p,L.either(p,Sc.whole(p,_),D.of(x)),L.either(p,Sc.whole(p,a2),D.of(y)))) == want : S.Value}
      %Equal.sym(S.Value,a2,C.type_of(t),two) :
        {S.choose(S.invert(F.float(p,C.type_of(z))),D.of(l),L.both(p,L.either(p,Sc.whole(p,C.type_of(r)),D.of(x)),L.either(p,Sc.whole(p,_),D.of(y)))) == want : S.Value}
      sum(z,p,l,r,x,t,y,m,same)
    case LT{} EQ{}: {==}
    case LT{} GT{}: {==}
    case EQ{} _: {==}
    case GT{} _: {==}

# The tests on a declaration, once the symbol exists.
def judged(a: Bool,b: Bool,+p: S.Policy,+value: S.Value,+v: Maybe<&2,Bool>,+other: S.Value,+o: Maybe<&2,Bool>,ok: {value == D.of(v) : S.Value},rest: {other == D.of(o) : S.Value}) ->
  {S.choose(L.both(p,S.bit(a),S.bit(b)),value,other) == D.of(Bool.pick(Maybe<&2,Bool>,a,Bool.pick(Maybe<&2,Bool>,b,v,o),o)) : S.Value}:
  match a b:
    case True{} True{}: ok
    case True{} False{}: rest
    case False{} _: rest

def kept(a: Bool,f: Bool,q: Cmp,+x: Nat,+y: Nat,+p: S.Policy,+value: S.Value,+v: Maybe<&2,Bool>,+other: S.Value,+o: Maybe<&2,Bool>,
         ok: Reads(q,value,D.of(v)),rest: {other == D.of(o) : S.Value}) ->
  {S.choose(L.both(p,L.both(p,L.both(p,S.bit(a),S.bit(f)),L.equals(p,S.widen32(S.within(Cmp.is_lt(q),S.word(x))),10n)),
     S.binary(S.SignedLt32{},p,S.within(Cmp.is_lt(q),S.word(y)),S.word(0n))),value,other) ==
   D.of(Bool.pick(Maybe<&2,Bool>,a,Bool.pick(Maybe<&2,Bool>,f,C.ranged(q,Bool.pick(Maybe<&2,Bool>,Nat.is_eq(S.link(True{},x),10n),
     Bool.pick(Maybe<&2,Bool>,Cmp.is_lt(Z.compare32(y,0n)),v,o),o)),o),o)) : S.Value}:
  match a f q:
    case False{} _ _: rest
    case True{} False{} _: rest
    case True{} True{} LT{}: judged(Nat.is_eq(S.link(True{},x),10n),Cmp.is_lt(Z.compare32(y,0n)),p,value,v,other,o,ok,rest)
    case True{} True{} EQ{}: {==}
    case True{} True{} GT{}: {==}

# The type that the numeric type query finds for a type index.
def found(+c: C.Site,+id: Nat) -> S.Value:
  NC.run(C.ts(c),id,C.policy(c))

def resolved(+c: C.Site,+id: Nat) -> Maybe<&2,Nat>:
  C.found_type(found(c,id))

def resolves(+c: C.Site,+id: Nat) -> {C.type_of(resolved(c,id)) == found(c,id) : S.Value}:
  C.kept_type(found(c,id),NW.word(C.ts(c),id,C.modulus(c)))

def asked(+c: C.Site,+id: Nat) -> {F.asked(False{},C.policy(c),C.source(c),S.word(id)) == C.type_of(resolved(c,id)) : S.Value}:
  Equal.trans(S.Value,F.numeric(C.policy(c),C.source(c),S.word(id)),found(c,id),C.type_of(resolved(c,id)),
    NC.normal(C.ts(c),id,C.policy(c)),
    Equal.sym(S.Value,C.type_of(resolved(c,id)),found(c,id),resolves(c,id)))

def value(+f: Nat,+c: C.Site,+i: Nat,+d: Nat) -> S.Value:
  Q.walk(C.calls(c),f,C.policy(c),C.source(c),S.word(i),S.word(d))

def integers(+c: C.Site,+i: Nat,+e: Nat) -> Maybe<&2,Bool>:
  LC.reply(C.calls(c),C.xs(c),C.ys(c),i,e,C.use(c))

def whole(+c: C.Site,+i: Nat,+e: Nat) ->
  {L.trial(False{},C.calls(c),C.policy(c),C.source(c),S.word(i),S.word(e)) == D.of(integers(c,i,e)) : S.Value}:
  +n = C.calls(c)
  +p = C.policy(c)
  +a = LC.value(n,C.xs(c),C.ys(c),i,e,C.use(c))
  Equal.trans(S.Value,L.trial(False{},n,p,C.source(c),S.word(i),S.word(e)),a,D.of(integers(c,i,e)),
    Sc.same(n,False{},p,C.xs(c),C.ts(c),C.ys(c),S.word(i),S.word(e)),
    Equal.sym(S.Value,D.of(integers(c,i,e)),a,LC.replies(n,C.xs(c),C.ys(c),i,e,C.use(c))))

# The facts about a row, given the answers of the nested calls.
def facts(+c: C.Site,+i: Nat,+e: Nat,+n: List<&2,Nat>,v5: Maybe<&2,Bool>,y: Maybe<&2,Bool>,v9: Maybe<&2,Bool>,x: Maybe<&2,Bool>,v: Maybe<&2,Bool>) -> C.Facts:
  C.Known{resolved(c,L.link(n,10n)),resolved(c,C.link_type(c,L.link(n,7n))),resolved(c,C.link_type(c,L.link(n,8n))),v5,y,v9,x,v,integers(c,i,e)}

def meaning(f: Nat,+c: C.Site,+i: Nat,+d: Nat) -> Maybe<&2,Bool>:
  match f:
    case 0n: None{}
    case 1n+ +g:
      +n = S.row_at(C.xs(c),i)
      +e = C.deeper(d)
      C.at_call(c,i,d,facts(c,i,e,n,meaning(g,c,L.link(n,5n),e),meaning(g,c,L.link(n,8n),e),meaning(g,c,L.link(n,9n),e),meaning(g,c,L.link(n,7n),e),
        meaning(g,c,C.aim(c,C.symbol_of(c,n)),e)))

# A declaration's value and an operand's type, read through their rows.
def aimed(q: Cmp,+g: Nat,+c: C.Site,+w: Nat,+e: Nat,+v: Maybe<&2,Bool>,eq: {value(g,c,S.link(True{},w),e) == D.of(v) : S.Value}) ->
  Reads(q,Q.walk(C.calls(c),g,C.policy(c),C.source(c),S.widen32(S.within(Cmp.is_lt(q),S.word(w))),S.word(e)),D.of(v)):
  match q:
    case LT{}: eq
    case EQ{}: Unit{}
    case GT{}: Unit{}

def typed(q: Cmp,+c: C.Site,+w: Nat) ->
  Reads(q,F.asked(False{},C.policy(c),C.source(c),S.widen32(S.within(Cmp.is_lt(q),S.word(w)))),C.type_of(resolved(c,S.link(True{},w)))):
  match q:
    case LT{}: asked(c,S.link(True{},w))
    case EQ{}: Unit{}
    case GT{}: Unit{}

def symbol(q: Cmp,+g: Nat,+c: C.Site,+s: List<&2,Nat>,+e: Nat,+v: Maybe<&2,Bool>,+other: S.Value,+o: Maybe<&2,Bool>,
           eq: {value(g,c,C.aim(c,s),e) == D.of(v) : S.Value},rest: {other == D.of(o) : S.Value}) ->
  {Q.named(C.policy(c),C.source(c),S.within(Cmp.is_lt(q),D.row(s)),
     Q.walk(C.calls(c),g,C.policy(c),C.source(c),S.widen32(L.column(C.source(c),S.within(Cmp.is_lt(q),D.row(s)),8n)),S.word(e)),other) ==
   D.of(C.ranged(q,C.declared_value(c,s,v,o))) : S.Value}:
  match q:
    case LT{}:
      +row = S.row_at(C.xs(c),S.cell(s,2n))
      +k = Nat.cmp(S.cell(s,2n),S.rows(C.xs(c)))
      kept(Cmp.is_ge(Z.compare(S.cell(s,2n),0n)),Nat.is_eq(B.masked(64n,S.cell(s,5n),8n),0n),k,S.cell(row,2n),S.cell(row,7n),C.policy(c),
        Q.walk(C.calls(c),g,C.policy(c),C.source(c),S.widen32(S.within(Cmp.is_lt(k),S.word(S.cell(row,8n)))),S.word(e)),v,other,o,
        aimed(k,g,c,S.cell(row,8n),e,v,eq),rest)
    case EQ{}: {==}
    case GT{}: {==}

def name(a: Bool,b: Bool,z: Maybe<&2,Nat>,+c: C.Site,+n: List<&2,Nat>,+p: S.Policy,+named: S.Value,+v: Maybe<&2,Bool>,+other: S.Value,+o: Maybe<&2,Bool>,
         ok: {named == D.of(C.ranged(Nat.cmp(L.link(n,11n),S.rows(C.ys(c))),C.declared_value(c,C.symbol_of(c,n),v,o))) : S.Value},rest: {other == D.of(o) : S.Value}) ->
  {S.choose(L.both(p,L.both(p,S.bit(a),S.bit(b)),F.float(p,C.type_of(z))),named,other) == D.of(Bool.pick(Maybe<&2,Bool>,Bool.and(a,b),C.by_type(z,c,n,v,o),o)) : S.Value}:
  match a b z:
    case False{} _ _: rest
    case True{} False{} _: rest
    case True{} True{} None{}: {==}
    case True{} True{} Some{+w}:
      +x = C.ranged(Nat.cmp(L.link(n,11n),S.rows(C.ys(c))),C.declared_value(c,C.symbol_of(c,n),v,o))
      %Equal.sym(S.Value,F.float(p,S.word(w)),S.bit(C.single(w)),floats(w,p)) :
        {S.choose(L.both(p,S.bit(True{}),_),named,other) == D.of(Bool.pick(Maybe<&2,Bool>,C.single(w),x,o)) : S.Value}
      rungs(True{},C.single(w),p,named,other,x,o,ok,rest)

def counted(a: Bool,b: Bool,+p: S.Policy,+other: S.Value,+o: Maybe<&2,Bool>,rest: {other == D.of(o) : S.Value}) ->
  {S.choose(L.either(p,S.bit(a),S.bit(b)),S.bit(True{}),other) == D.of(Bool.pick(Maybe<&2,Bool>,a,Some{True{}},Bool.pick(Maybe<&2,Bool>,b,Some{True{}},o))) : S.Value}:
  match a b:
    case True{} _: {==}
    case False{} True{}: {==}
    case False{} False{}: rest

# What a node says once it is no number and no name of such a value.
def row(+q1: Cmp,+q2: Cmp,+c: C.Site,+n: List<&2,Nat>,+a1: S.Value,+a2: S.Value,+k1: Nat,+k2: Nat,
        +z: Maybe<&2,Nat>,+r: Maybe<&2,Nat>,+t: Maybe<&2,Nat>,+v5: Maybe<&2,Bool>,+y: Maybe<&2,Bool>,+v9: Maybe<&2,Bool>,+x: Maybe<&2,Bool>,+l: Maybe<&2,Bool>,
        one: Reads(q1,a1,C.type_of(r)),two: Reads(q2,a2,C.type_of(t))) ->
  {S.choose(L.both(C.policy(c),S.bit(C.kind(n,11n)),S.bit(Bool.not(Nat.is_eq(B.masked(64n,S.cell(n,1n),64n),0n)))),D.of(v5),
   S.choose(L.both(C.policy(c),S.bit(C.kind(n,27n)),S.bit(Cmp.is_ge(Z.compare32(S.cell(n,9n),0n)))),L.both(C.policy(c),D.of(y),D.of(v9)),
   S.choose(L.both(C.policy(c),S.bit(C.kind(n,18n)),S.bit(C.op(n,22n))),D.of(x),
   S.choose(L.both(C.policy(c),S.bit(C.kind(n,19n)),Q.numeric_op(C.policy(c),S.word(S.cell(n,0n)))),
     S.seq(S.within(Cmp.is_lt(q1),S.word(k1)),S.seq(S.within(Cmp.is_lt(q2),S.word(k2)),
       S.choose(S.invert(F.float(C.policy(c),C.type_of(z))),D.of(l),
         L.both(C.policy(c),L.either(C.policy(c),Sc.whole(C.policy(c),a1),D.of(x)),L.either(C.policy(c),Sc.whole(C.policy(c),a2),D.of(y)))))),S.bit(False{}))))) ==
   D.of(Bool.pick(Maybe<&2,Bool>,Bool.and(C.kind(n,11n),Bool.not(Nat.is_eq(B.masked(64n,S.cell(n,1n),64n),0n))),v5,
     Bool.pick(Maybe<&2,Bool>,Bool.and(C.kind(n,27n),Cmp.is_ge(Z.compare32(S.cell(n,9n),0n))),D.together(y,v9),
     Bool.pick(Maybe<&2,Bool>,Bool.and(C.kind(n,18n),C.op(n,22n)),x,
     Bool.pick(Maybe<&2,Bool>,Bool.and(C.kind(n,19n),C.numeric_op(n)),C.ranged(q1,C.ranged(q2,C.operate(z,l,D.together(C.operand(r,x),C.operand(t,y))))),Some{False{}}))))) : S.Value}:
  +p = C.policy(c)
  +w4 = C.ranged(q1,C.ranged(q2,C.operate(z,l,D.together(C.operand(r,x),C.operand(t,y)))))
  +e4 = S.seq(S.within(Cmp.is_lt(q1),S.word(k1)),S.seq(S.within(Cmp.is_lt(q2),S.word(k2)),
       S.choose(S.invert(F.float(p,C.type_of(z))),D.of(l),L.both(p,L.either(p,Sc.whole(p,a1),D.of(x)),L.either(p,Sc.whole(p,a2),D.of(y))))))
  +s4 = S.choose(L.both(p,S.bit(C.kind(n,19n)),Q.numeric_op(p,S.word(S.cell(n,0n)))),e4,S.bit(False{}))
  +m4 = Bool.pick(Maybe<&2,Bool>,Bool.and(C.kind(n,19n),C.numeric_op(n)),w4,Some{False{}})
  +s3 = S.choose(L.both(p,S.bit(C.kind(n,18n)),S.bit(C.op(n,22n))),D.of(x),s4)
  +m3 = Bool.pick(Maybe<&2,Bool>,Bool.and(C.kind(n,18n),C.op(n,22n)),x,m4)
  +s2 = S.choose(L.both(p,S.bit(C.kind(n,27n)),S.bit(Cmp.is_ge(Z.compare32(S.cell(n,9n),0n)))),L.both(p,D.of(y),D.of(v9)),s3)
  +m2 = Bool.pick(Maybe<&2,Bool>,Bool.and(C.kind(n,27n),Cmp.is_ge(Z.compare32(S.cell(n,9n),0n))),D.together(y,v9),m3)
  rungs(C.kind(n,11n),Bool.not(Nat.is_eq(B.masked(64n,S.cell(n,1n),64n),0n)),p,D.of(v5),s2,v5,m2,{==},
    rungs(C.kind(n,27n),Cmp.is_ge(Z.compare32(S.cell(n,9n),0n)),p,L.both(p,D.of(y),D.of(v9)),s3,D.together(y,v9),m3,
      Equal.sym(S.Value,D.of(D.together(y,v9)),L.both(p,D.of(y),D.of(v9)),D.conjunction(y,v9,C.run(c))),
      rungs(C.kind(n,18n),C.op(n,22n),p,D.of(x),s4,x,m4,{==},
        %Equal.sym(S.Value,Q.numeric_op(p,S.word(S.cell(n,0n))),S.bit(C.numeric_op(n)),operators(C.op(n,21n),C.op(n,22n),C.op(n,23n),C.op(n,24n),C.op(n,25n),p)) :
          {S.choose(L.both(p,S.bit(C.kind(n,19n)),_),e4,S.bit(False{})) == D.of(m4) : S.Value}
        rungs(C.kind(n,19n),C.numeric_op(n),p,e4,S.bit(False{}),w4,Some{False{}},
          arithmetics(q1,q2,p,C.run(c),{==},k1,k2,z,a1,a2,l,r,x,t,y,one,two),{==}))))

# The answers of the nested calls agree with their meaning.
def Same(+f: Nat,+c: C.Site,+e: Nat) -> Type:
  @+j: Nat -> {value(f,c,j,e) == D.of(meaning(f,c,j,e)) : S.Value}

def facts_at(+g: Nat,+c: C.Site,+i: Nat,+e: Nat,+n: List<&2,Nat>) -> C.Facts:
  facts(c,i,e,n,meaning(g,c,L.link(n,5n),e),meaning(g,c,L.link(n,8n),e),meaning(g,c,L.link(n,9n),e),meaning(g,c,L.link(n,7n),e),
    meaning(g,c,C.aim(c,C.symbol_of(c,n)),e))

def others(+g: Nat,+c: C.Site,+i: Nat,+e: Nat,+n: List<&2,Nat>,
           h5: {value(g,c,L.link(n,5n),e) == D.of(meaning(g,c,L.link(n,5n),e)) : S.Value},+h8: {value(g,c,L.link(n,8n),e) == D.of(meaning(g,c,L.link(n,8n),e)) : S.Value},
           h9: {value(g,c,L.link(n,9n),e) == D.of(meaning(g,c,L.link(n,9n),e)) : S.Value},+h7: {value(g,c,L.link(n,7n),e) == D.of(meaning(g,c,L.link(n,7n),e)) : S.Value}) ->
  {Q.rest(C.policy(c),C.source(c),D.row(n),Q.asks(F.none(),C.policy(c),C.source(c),D.row(n)),
     Q.Of{value(g,c,L.link(n,5n),e),value(g,c,L.link(n,8n),e),value(g,c,L.link(n,9n),e),value(g,c,L.link(n,7n),e),value(g,c,L.link(n,7n),e),value(g,c,L.link(n,8n),e),
       L.trial(False{},C.calls(c),C.policy(c),C.source(c),S.word(i),S.word(e))}) == D.of(C.nameless(c,n,facts_at(g,c,i,e,n))) : S.Value}:
  +p = C.policy(c)
  +r = C.source(c)
  +w = D.row(n)
  +want = D.of(C.nameless(c,n,facts_at(g,c,i,e,n)))
  +j7 = L.link(n,7n)
  +j8 = L.link(n,8n)
  +q1 = Nat.cmp(j7,S.rows(C.xs(c)))
  +q2 = Nat.cmp(j8,S.rows(C.xs(c)))
  +k1 = S.cell(S.row_at(C.xs(c),j7),10n)
  +k2 = S.cell(S.row_at(C.xs(c),j8),10n)
  +a1 = F.asked(False{},p,r,S.widen32(S.within(Cmp.is_lt(q1),S.word(k1))))
  +a2 = F.asked(False{},p,r,S.widen32(S.within(Cmp.is_lt(q2),S.word(k2))))
  +z = resolved(c,L.link(n,10n))
  +v5 = meaning(g,c,L.link(n,5n),e)
  +y = meaning(g,c,j8,e)
  +v9 = meaning(g,c,L.link(n,9n),e)
  +x = meaning(g,c,j7,e)
  +l = integers(c,i,e)
  +s5 = value(g,c,L.link(n,5n),e)
  +s8 = value(g,c,j8,e)
  +s9 = value(g,c,L.link(n,9n),e)
  +s7 = value(g,c,j7,e)
  +sl = L.trial(False{},C.calls(c),p,r,S.word(i),S.word(e))
  %Equal.sym(S.Value,F.asked(False{},p,r,S.word(L.link(n,10n))),C.type_of(z),asked(c,L.link(n,10n))) :
    {Q.rest(p,r,w,Q.Asked{_,a1,a2},Q.Of{s5,s8,s9,s7,s7,s8,sl}) == want : S.Value}
  %Equal.sym(S.Value,s5,D.of(v5),h5) : {Q.rest(p,r,w,Q.Asked{C.type_of(z),a1,a2},Q.Of{_,s8,s9,s7,s7,s8,sl}) == want : S.Value}
  %Equal.sym(S.Value,s8,D.of(y),h8) : {Q.rest(p,r,w,Q.Asked{C.type_of(z),a1,a2},Q.Of{D.of(v5),_,s9,s7,s7,_,sl}) == want : S.Value}
  %Equal.sym(S.Value,s9,D.of(v9),h9) : {Q.rest(p,r,w,Q.Asked{C.type_of(z),a1,a2},Q.Of{D.of(v5),D.of(y),_,s7,s7,D.of(y),sl}) == want : S.Value}
  %Equal.sym(S.Value,s7,D.of(x),h7) : {Q.rest(p,r,w,Q.Asked{C.type_of(z),a1,a2},Q.Of{D.of(v5),D.of(y),D.of(v9),_,_,D.of(y),sl}) == want : S.Value}
  %Equal.sym(S.Value,sl,D.of(l),whole(c,i,e)) : {Q.rest(p,r,w,Q.Asked{C.type_of(z),a1,a2},Q.Of{D.of(v5),D.of(y),D.of(v9),D.of(x),D.of(x),D.of(y),_}) == want : S.Value}
  row(q1,q2,c,n,a1,a2,k1,k2,z,resolved(c,C.link_type(c,j7)),resolved(c,C.link_type(c,j8)),v5,y,v9,x,l,typed(q1,c,k1),typed(q2,c,k2))

def node(+g: Nat,+c: C.Site,+i: Nat,+e: Nat,+n: List<&2,Nat>,ha: Same(g,c,e),hb: Same(g,c,e),hc: Same(g,c,e),hd: Same(g,c,e),he: Same(g,c,e)) ->
  {Q.part(F.none(),C.calls(c),g,C.policy(c),C.source(c),S.word(i),S.word(e),D.row(n)) == D.of(C.at_node(c,n,facts_at(g,c,i,e,n))) : S.Value}:
  +p = C.policy(c)
  +r = C.source(c)
  +u = facts_at(g,c,i,e,n)
  +o = C.nameless(c,n,u)
  +s = C.symbol_of(c,n)
  +q = Nat.cmp(L.link(n,11n),S.rows(C.ys(c)))
  +src = S.within(Cmp.is_lt(q),D.row(s))
  +v = meaning(g,c,C.aim(c,s),e)
  +z = resolved(c,L.link(n,10n))
  +other = Q.rest(p,r,D.row(n),Q.asks(F.none(),p,r,D.row(n)),
     Q.Of{value(g,c,L.link(n,5n),e),value(g,c,L.link(n,8n),e),value(g,c,L.link(n,9n),e),value(g,c,L.link(n,7n),e),value(g,c,L.link(n,7n),e),value(g,c,L.link(n,8n),e),
       L.trial(False{},C.calls(c),p,r,S.word(i),S.word(e))})
  +named = Q.named(p,r,src,Q.walk(C.calls(c),g,p,r,S.widen32(L.column(r,src,8n)),S.word(e)),D.of(o))
  +g3 = Cmp.is_ge(Z.compare32(S.cell(n,11n),0n))
  %Equal.sym(S.Value,other,D.of(o),others(g,c,i,e,n,ha(L.link(n,5n)),hb(L.link(n,8n)),hc(L.link(n,9n)),hd(L.link(n,7n)))) :
    {Q.kinds(p,D.row(n),F.asked(False{},p,r,S.word(L.link(n,10n))),Q.named(p,r,src,Q.walk(C.calls(c),g,p,r,S.widen32(L.column(r,src,8n)),S.word(e)),_),_) == D.of(C.at_node(c,n,u)) : S.Value}
  %Equal.sym(S.Value,F.asked(False{},p,r,S.word(L.link(n,10n))),C.type_of(z),asked(c,L.link(n,10n))) :
    {Q.kinds(p,D.row(n),_,named,D.of(o)) == D.of(C.at_node(c,n,u)) : S.Value}
  counted(C.kind(n,13n),C.kind(n,12n),p,S.choose(L.both(p,L.both(p,S.bit(C.kind(n,17n)),S.bit(g3)),F.float(p,C.type_of(z))),named,D.of(o)),C.by_name(c,n,u),
    name(C.kind(n,17n),g3,z,c,n,p,named,v,D.of(o),o,symbol(q,g,c,s,e,v,D.of(o),o,he(C.aim(c,s)),{==}),{==}))

def stops(a: Bool,t: Cmp,q: Cmp,+p: S.Policy,+g: Nat,+c: C.Site,+i: Nat,+e: Nat,+n: List<&2,Nat>,+x: Maybe<&2,Bool>,
          ok: {Q.part(F.none(),C.calls(c),g,C.policy(c),C.source(c),S.word(i),S.word(e),D.row(n)) == D.of(x) : S.Value}) ->
  {S.choose(L.either(p,S.bit(a),S.bit(Cmp.is_gt(t))),S.bit(False{}),
     Q.part(F.none(),C.calls(c),g,C.policy(c),C.source(c),S.word(i),S.word(e),S.within(Cmp.is_lt(q),D.row(n)))) ==
   D.of(Bool.pick(Maybe<&2,Bool>,a,Some{False{}},Bool.pick(Maybe<&2,Bool>,Cmp.is_le(t),C.ranged(q,x),Some{False{}}))) : S.Value}:
  match a t q:
    case True{} _ _: {==}
    case False{} GT{} _: {==}
    case False{} LT{} LT{}: ok
    case False{} LT{} EQ{}: {==}
    case False{} LT{} GT{}: {==}
    case False{} EQ{} LT{}: ok
    case False{} EQ{} EQ{}: {==}
    case False{} EQ{} GT{}: {==}

def means(f: Nat,+c: C.Site,+i: Nat,+d: Nat) -> {value(f,c,i,d) == D.of(meaning(f,c,i,d)) : S.Value}:
  match f:
    case 0n: {==}
    case 1n+ +g:
      +e = C.deeper(d)
      +n = S.row_at(C.xs(c),i)
      stops(Cmp.is_lt(Z.compare(i,0n)),Z.compare(d,64n),Nat.cmp(i,S.rows(C.xs(c))),C.policy(c),g,c,i,e,n,C.at_node(c,n,facts_at(g,c,i,e,n)),
        node(g,c,i,e,n,+j => means(g,c,j,e),+j => means(g,c,j,e),+j => means(g,c,j,e),+j => means(g,c,j,e),+j => means(g,c,j,e)))

# The nested calls of the emitted code answer with their meaning.
def Runs(+f: Nat,+c: C.Site,+k: W.Code,+d: Nat,+b: W.Locals) -> Type:
  @+j: Nat -> {Out.exact(C.nested(c,k,j,d,b)) == D.of(meaning(f,c,j,C.deeper(d))) : S.Value}

def Types(+c: C.Site) -> Type:
  @+id: Nat -> @+b: W.Locals -> {Out.exact(C.typing(c,id,b)) == C.type_of(resolved(c,id)) : S.Value}

def holds(+f: Nat,+c: C.Site,+k: W.Code,+i: Nat,+d: Nat,+b: W.Locals,asks: Types(c),again: Types(c),third: Types(c),
          ha: Runs(f,c,k,d,b),hb: Runs(f,c,k,d,b),hc: Runs(f,c,k,d,b),hd: Runs(f,c,k,d,b),he: Runs(f,c,k,d,b),
          ints: {Out.exact(C.integers(c,i,d,b)) == D.of(integers(c,i,C.deeper(d))) : S.Value}) ->
  C.Holds(c,k,i,d,b,S.row_at(C.xs(c),i),facts_at(f,c,i,C.deeper(d),S.row_at(C.xs(c),i))):
  +n = S.row_at(C.xs(c),i)
  (asks(L.link(n,10n),b),(again(C.link_type(c,L.link(n,7n)),b),(third(C.link_type(c,L.link(n,8n)),b),(ha(L.link(n,5n)),(hb(L.link(n,8n)),(hc(L.link(n,9n)),
    (hd(L.link(n,7n)),(he(C.aim(c,C.symbol_of(c,n))),ints))))))))

# The emitted code calls itself, the type query and the integer check.
def here(+c: C.Site) -> C.Site:
  C.At{C.nodes(c),C.types(c),C.symbols(c),C.program(c),NS.callee(T.check_float_literal_tree_body()),C.calls(c),C.modulus(c)}

def child(f: Nat,+c: C.Site) -> W.Code:
  match f:
    case 0n: W.exhausted()
    case 1n+g: C.linked(here(c),child(g,c))

def types(+c: C.Site,+id: Nat,+b: W.Locals) -> {Out.exact(C.typing(here(c),id,b)) == C.type_of(resolved(here(c),id)) : S.Value}:
  +a = here(c)
  Equal.trans(S.Value,Out.exact(C.typing(a,id,b)),found(a,id),C.type_of(resolved(a,id)),
    NX.open(True{},C.ts(a),id,C.place(a),W.SetAt{0n,C.record(a),W.SetAt{1n,W.Long{id},W.shared(b)}},C.modulus(a)),
    Equal.sym(S.Value,C.type_of(resolved(a,id)),found(a,id),resolves(a,id)))

def counts(+c: C.Site,+i: Nat,+d: Nat,+b: W.Locals) -> {Out.exact(C.integers(here(c),i,d,b)) == D.of(integers(here(c),i,C.deeper(d))) : S.Value}:
  +a = here(c)
  +e = C.deeper(d)
  +v = LC.value(C.calls(a),C.xs(a),C.ys(a),i,e,C.use(a))
  Equal.trans(S.Value,Out.exact(C.integers(a,i,d,b)),v,D.of(integers(a,i,e)),
    LC.nested(C.calls(a),C.xs(a),C.ys(a),C.program(a),C.data(C.nodes(a)),C.header(C.nodes(a)),C.data(C.symbols(a)),C.header(C.symbols(a)),C.wide(a),i,e,W.shared(b),C.use(a)),
    Equal.sym(S.Value,D.of(integers(a,i,e)),v,LC.replies(C.calls(a),C.xs(a),C.ys(a),i,e,C.use(a))))

# The code of one more call. The proofs below compare codes only here.
def opened(+g: Nat,+c: C.Site) -> {C.linked(here(c),child(g,c)) == child(1n+g,c) : W.Code}:
  {==}

def settled(+g: Nat,+c: C.Site,+i: Nat,+d: Nat) ->
  {C.at_call(c,i,d,facts_at(g,c,i,C.deeper(d),S.row_at(C.xs(c),i))) == meaning(1n+g,c,i,d) : Maybe<&2,Bool>}:
  {==}

def nested_exact(+f: W.Flow) -> {D.see(False{},f) == Out.exact(f) : S.Value}:
  {==}

# One call at any depth.
def inner(f: Nat,+c: C.Site,+i: Nat,+d: Nat,+b: W.Locals) ->
  {Out.exact(D.at(child(f,c),D.ready(C.args(False{},C.record(here(c)),i,d,b)),C.run(here(c)))) == D.of(meaning(f,here(c),i,d)) : S.Value}:
  match f:
    case 0n: {==}
    case 1n+ +g:
      %opened(g,c) : {Out.exact(D.at(_,D.ready(C.args(False{},C.record(here(c)),i,d,b)),C.run(here(c)))) == D.of(meaning(1n+g,here(c),i,d)) : S.Value}
      %settled(g,here(c),i,d) : {Out.exact(D.at(C.linked(here(c),child(g,c)),D.ready(C.args(False{},C.record(here(c)),i,d,b)),C.run(here(c)))) == D.of(_) : S.Value}
      %nested_exact(D.at(C.linked(here(c),child(g,c)),D.ready(C.args(False{},C.record(here(c)),i,d,b)),C.run(here(c)))) :
        {_ == D.of(C.at_call(here(c),i,d,facts_at(g,here(c),i,C.deeper(d),S.row_at(C.xs(here(c)),i)))) : S.Value}
      C.level(False{},here(c),child(g,c),i,d,b,facts_at(g,here(c),i,C.deeper(d),S.row_at(C.xs(here(c)),i)),
        holds(g,here(c),child(g,c),i,d,b,+id => +b => types(c,id,b),+id => +b => types(c,id,b),+id => +b => types(c,id,b),
          +j => inner(g,c,j,C.deeper(d),W.shared(b)),
          +j => inner(g,c,j,C.deeper(d),W.shared(b)),
          +j => inner(g,c,j,C.deeper(d),W.shared(b)),
          +j => inner(g,c,j,C.deeper(d),W.shared(b)),
          +j => inner(g,c,j,C.deeper(d),W.shared(b)),counts(c,i,d,b)),
        holds(g,here(c),child(g,c),i,d,b,+id => +b => types(c,id,b),+id => +b => types(c,id,b),+id => +b => types(c,id,b),
          +j => inner(g,c,j,C.deeper(d),W.shared(b)),
          +j => inner(g,c,j,C.deeper(d),W.shared(b)),
          +j => inner(g,c,j,C.deeper(d),W.shared(b)),
          +j => inner(g,c,j,C.deeper(d),W.shared(b)),
          +j => inner(g,c,j,C.deeper(d),W.shared(b)),counts(c,i,d,b)),
        holds(g,here(c),child(g,c),i,d,b,+id => +b => types(c,id,b),+id => +b => types(c,id,b),+id => +b => types(c,id,b),
          +j => inner(g,c,j,C.deeper(d),W.shared(b)),
          +j => inner(g,c,j,C.deeper(d),W.shared(b)),
          +j => inner(g,c,j,C.deeper(d),W.shared(b)),
          +j => inner(g,c,j,C.deeper(d),W.shared(b)),
          +j => inner(g,c,j,C.deeper(d),W.shared(b)),counts(c,i,d,b)),
        holds(g,here(c),child(g,c),i,d,b,+id => +b => types(c,id,b),+id => +b => types(c,id,b),+id => +b => types(c,id,b),
          +j => inner(g,c,j,C.deeper(d),W.shared(b)),
          +j => inner(g,c,j,C.deeper(d),W.shared(b)),
          +j => inner(g,c,j,C.deeper(d),W.shared(b)),
          +j => inner(g,c,j,C.deeper(d),W.shared(b)),
          +j => inner(g,c,j,C.deeper(d),W.shared(b)),counts(c,i,d,b)))

# One call of the function itself, with its arguments in its own locals.
def entry(f: Nat,+c: C.Site,+i: Nat,+d: Nat,+b: W.Locals) ->
  {D.see(True{},D.at(child(f,c),D.ready(C.args(True{},C.record(here(c)),i,d,b)),C.run(here(c)))) == value(f,here(c),i,d) : S.Value}:
  match f:
    case 0n: {==}
    case 1n+ +g:
      +want = value(1n+g,here(c),i,d)
      %opened(g,c) : {D.see(True{},D.at(_,D.ready(C.args(True{},C.record(here(c)),i,d,b)),C.run(here(c)))) == want : S.Value}
      %Equal.sym(S.Value,want,D.of(meaning(1n+g,here(c),i,d)),means(1n+g,here(c),i,d)) :
        {D.see(True{},D.at(C.linked(here(c),child(g,c)),D.ready(C.args(True{},C.record(here(c)),i,d,b)),C.run(here(c)))) == _ : S.Value}
      %settled(g,here(c),i,d) : {D.see(True{},D.at(C.linked(here(c),child(g,c)),D.ready(C.args(True{},C.record(here(c)),i,d,b)),C.run(here(c)))) == D.of(_) : S.Value}
      C.level(True{},here(c),child(g,c),i,d,b,facts_at(g,here(c),i,C.deeper(d),S.row_at(C.xs(here(c)),i)),
        holds(g,here(c),child(g,c),i,d,b,+id => +b => types(c,id,b),+id => +b => types(c,id,b),+id => +b => types(c,id,b),
          +j => inner(g,c,j,C.deeper(d),W.shared(b)),
          +j => inner(g,c,j,C.deeper(d),W.shared(b)),
          +j => inner(g,c,j,C.deeper(d),W.shared(b)),
          +j => inner(g,c,j,C.deeper(d),W.shared(b)),
          +j => inner(g,c,j,C.deeper(d),W.shared(b)),counts(c,i,d,b)),
        holds(g,here(c),child(g,c),i,d,b,+id => +b => types(c,id,b),+id => +b => types(c,id,b),+id => +b => types(c,id,b),
          +j => inner(g,c,j,C.deeper(d),W.shared(b)),
          +j => inner(g,c,j,C.deeper(d),W.shared(b)),
          +j => inner(g,c,j,C.deeper(d),W.shared(b)),
          +j => inner(g,c,j,C.deeper(d),W.shared(b)),
          +j => inner(g,c,j,C.deeper(d),W.shared(b)),counts(c,i,d,b)),
        holds(g,here(c),child(g,c),i,d,b,+id => +b => types(c,id,b),+id => +b => types(c,id,b),+id => +b => types(c,id,b),
          +j => inner(g,c,j,C.deeper(d),W.shared(b)),
          +j => inner(g,c,j,C.deeper(d),W.shared(b)),
          +j => inner(g,c,j,C.deeper(d),W.shared(b)),
          +j => inner(g,c,j,C.deeper(d),W.shared(b)),
          +j => inner(g,c,j,C.deeper(d),W.shared(b)),counts(c,i,d,b)),
        holds(g,here(c),child(g,c),i,d,b,+id => +b => types(c,id,b),+id => +b => types(c,id,b),+id => +b => types(c,id,b),
          +j => inner(g,c,j,C.deeper(d),W.shared(b)),
          +j => inner(g,c,j,C.deeper(d),W.shared(b)),
          +j => inner(g,c,j,C.deeper(d),W.shared(b)),
          +j => inner(g,c,j,C.deeper(d),W.shared(b)),
          +j => inner(g,c,j,C.deeper(d),W.shared(b)),counts(c,i,d,b)))
