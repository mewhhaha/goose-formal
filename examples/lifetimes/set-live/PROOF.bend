import Base
import ./LAWS.bend as L
import ./Capture.bend as C
import ./Goose.bend as G
import ./LiveCalls.bend as H
import ./LiveCallsTie.bend as Checks
import ./LiveEntry.bend as N
import ./LiveSource.bend as Q
import ./LiveState.bend as D
import ./LiveSummary.bend as M
import ./LiveTie.bend as Tie
import ./LiveUpdate.bend as Y
import ./Model.bend as Model
import ./Requires.bend as Requires
import ./Safety.bend as Safety
import ./Semantics.bend as S

# The entry condition with the number 64 left open, which keeps every
# comparison from writing it out.
def entry_by(+u: Nat) -> G.Expr:
  G.Binary{S.And{}, G.Binary{S.Lt{}, G.Name{1n}, G.Length{G.Member{0n, 7n}}}, G.Binary{S.And{}, G.Binary{S.Lt{}, G.Name{1n}, G.Length{G.Member{0n, 60n}}}, G.Binary{S.And{}, G.Not{G.Binary{S.SignedLe{}, G.Length{G.Member{0n, 85n}}, G.SignedShr{G.Name{1n}, G.Integer{6n}}}}, G.Binary{S.And{}, G.Not{G.Binary{S.SignedLt{}, G.Binary{S.SignedMul{False{}}, G.Integer{u}, G.Length{G.Member{0n, 86n}}}, G.Length{G.Member{0n, 85n}}}}, G.Binary{S.And{}, G.Binary{S.Lt{}, G.SignedShr{G.Name{1n}, G.Integer{6n}}, G.Length{G.Member{0n, 85n}}}, G.Binary{S.And{}, G.Binary{S.Lt{}, G.SignedShr{G.SignedShr{G.Name{1n}, G.Integer{6n}}, G.Integer{6n}}, G.Length{G.Member{0n, 86n}}}, G.Binary{S.And{}, G.Binary{S.Lt{}, G.SignedShr{G.Name{1n}, G.Integer{6n}}, G.Length{G.Member{0n, 88n}}}, G.Binary{S.And{}, G.Binary{S.Lt{}, G.SignedShr{G.SignedShr{G.Name{1n}, G.Integer{6n}}, G.Integer{6n}}, G.Length{G.Member{0n, 89n}}}, G.Binary{S.And{}, G.Binary{S.Lt{}, G.SignedShr{G.Name{1n}, G.Integer{6n}}, G.Length{G.Member{0n, 214n}}}, G.Binary{S.And{}, G.Binary{S.Lt{}, G.SignedShr{G.SignedShr{G.Name{1n}, G.Integer{6n}}, G.Integer{6n}}, G.Length{G.Member{0n, 215n}}}, G.Binary{S.And{}, G.Binary{S.Or{}, G.Not{G.Binary{S.SignedLt{}, G.SignedShr{G.Name{1n}, G.Integer{6n}}, G.Length{G.Member{0n, 87n}}}}, G.Binary{S.Lt{}, G.SignedShr{G.Name{1n}, G.Integer{6n}}, G.Length{G.Member{0n, 87n}}}}, G.Binary{S.And{}, G.Binary{S.Or{}, G.Not{G.Binary{S.And{}, G.Binary{S.SignedGe{}, G.Widen32{G.Column{G.Member{0n, 7n}, G.Pair{G.Name{1n}, G.Integer{0n}}}}, G.Integer{0n}}, G.Binary{S.SignedLt{}, G.Widen32{G.Column{G.Member{0n, 7n}, G.Pair{G.Name{1n}, G.Integer{0n}}}}, G.Length{G.Member{0n, 315n}}}}}, G.Binary{S.And{}, G.Binary{S.Lt{}, G.Widen32{G.Column{G.Member{0n, 7n}, G.Pair{G.Name{1n}, G.Integer{0n}}}}, G.Length{G.Member{0n, 315n}}}, G.Binary{S.Or{}, G.Not{G.Binary{S.SignedGe{}, G.Widen32{G.Column{G.Member{0n, 315n}, G.Pair{G.Widen32{G.Column{G.Member{0n, 7n}, G.Pair{G.Name{1n}, G.Integer{0n}}}}, G.Integer{0n}}}}, G.Integer{0n}}}, G.Binary{S.Lt{}, G.SignedShr{G.Widen32{G.Column{G.Member{0n, 315n}, G.Pair{G.Widen32{G.Column{G.Member{0n, 7n}, G.Pair{G.Name{1n}, G.Integer{0n}}}}, G.Integer{0n}}}}, G.Integer{6n}}, G.Length{G.Member{0n, 265n}}}}}}, G.Binary{S.And{}, G.Binary{S.Or{}, G.Not{G.Binary{S.SignedGt{}, G.Member{0n, 155n}, G.Integer{0n}}}, G.Binary{S.And{}, G.Binary{S.Lt{}, G.Member{0n, 155n}, G.Length{G.Member{0n, 9n}}}, G.Compute{S.Plus{}, True{}, G.Column{G.Member{0n, 9n}, G.Pair{G.Member{0n, 155n}, G.Integer{95n}}}, G.Integer{1n}}}}, G.Binary{S.And{}, G.Binary{S.Lt{}, G.Widen32{G.Column{G.Member{0n, 7n}, G.Pair{G.Name{1n}, G.Integer{2n}}}}, G.Length{G.Member{0n, 1n}}}, G.Binary{S.And{}, G.Binary{S.Eq{}, G.Widen32{G.Narrow{32n, G.Name{1n}}}, G.Name{1n}}, G.Binary{S.And{}, G.Binary{S.Eq{}, G.Widen32{G.Narrow{32n, G.Widen32{G.Column{G.Member{0n, 7n}, G.Pair{G.Name{1n}, G.Integer{2n}}}}}}, G.Widen32{G.Column{G.Member{0n, 7n}, G.Pair{G.Name{1n}, G.Integer{2n}}}}}, G.Binary{S.And{}, G.Compute{S.Plus{}, True{}, G.Member{0n, 290n}, G.Integer{1n}}, G.Binary{S.And{}, G.Compute{S.Plus{}, True{}, G.Member{0n, 81n}, G.Integer{1n}}, G.Binary{S.And{}, G.Compute{S.Plus{}, True{}, G.Member{0n, 72n}, G.Integer{1n}}, G.Binary{S.And{}, G.Compute{S.Plus{}, True{}, G.Member{0n, 129n}, G.Integer{1n}}, G.Binary{S.And{}, G.Compute{S.Plus{}, True{}, G.Member{0n, 130n}, G.Integer{1n}}, G.Binary{S.And{}, G.Compute{S.Plus{}, True{}, G.Compute{S.Plus{}, False{}, G.Member{0n, 130n}, G.Integer{1n}}, G.Integer{1n}}, G.Binary{S.And{}, G.Binary{S.Or{}, G.Not{G.Name{2n}}, G.Compute{S.Plus{}, True{}, G.Member{0n, 121n}, G.Integer{1n}}}, G.Binary{S.Or{}, G.Name{2n}, G.Binary{S.Or{}, G.Not{G.Binary{S.Ne{}, G.Column{G.Member{0n, 60n}, G.Pair{G.Name{1n}, G.Integer{5n}}}, G.Integer{0n}}}, G.Binary{S.Or{}, G.Not{G.Binary{S.Ne{}, G.Column{G.Member{0n, 7n}, G.Pair{G.Name{1n}, G.Integer{13n}}}, G.Integer{0n}}}, G.Binary{S.SignedGe{}, G.Member{0n, 121n}, G.Integer{1n}}}}}}}}}}}}}}}}}}}}}}}}}}}}

def entry_same() -> {entry_by(64n) == Requires.entry() : G.Expr}: {==}

def asked_by(+u: Nat, +p0: List<&2,List<&2,Nat>>,+p1: List<&2,List<&2,Nat>>,+p2: List<&2,List<&2,Nat>>,+p3: List<&2,List<&2,Nat>>,+p4: Nat,+p5: Nat,+p6: List<&2,List<&2,Nat>>,+p7: List<&2,List<&2,Nat>>,+p8: List<&2,List<&2,Nat>>,+p9: List<&2,List<&2,Nat>>,+p10: List<&2,List<&2,Nat>>,+p11: Nat,+p12: Nat,+p13: Nat,+p14: Bool,+p15: Nat,+p16: List<&2,List<&2,Nat>>,+p17: List<&2,List<&2,Nat>>,+p18: List<&2,List<&2,Nat>>,+p19: List<&2,List<&2,Nat>>,+p20: List<&2,List<&2,Nat>>,+p21: Bool,+p22: Nat,+p23: List<&2,List<&2,Nat>>,+p24: Nat,+p25: Bool) -> {G.eval(entry_by(u),C.inputs(p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25),S.Exact{}) == N.from_cells(u,D.Fixed{p3,p8,p14,p15,p21,p23},D.Life{p0,p1,p2,p4,p5,p6,p7,p9,p10,p11,p12,p13,p16,p17,p18,p19,p20,p22},S.bits64(p24),p25) : S.Value}: {==}

def over(+e: G.Expr, +f: G.Expr, +i: G.Env, +v: S.Value, +same: {e == f : G.Expr}, +to: {G.eval(e,i,S.Exact{}) == v : S.Value},
         +ok: {G.eval(f,i,S.Exact{}) == S.bit(True{}) : S.Value}) -> N.Holds(v):
  %to : {_ == S.bit(True{}) : S.Value}
  %Equal.sym(G.Expr,e,f,same) : {G.eval(_,i,S.Exact{}) == S.bit(True{}) : S.Value}
  ok

def allowed(+p0: List<&2,List<&2,Nat>>,+p1: List<&2,List<&2,Nat>>,+p2: List<&2,List<&2,Nat>>,+p3: List<&2,List<&2,Nat>>,+p4: Nat,+p5: Nat,+p6: List<&2,List<&2,Nat>>,+p7: List<&2,List<&2,Nat>>,+p8: List<&2,List<&2,Nat>>,+p9: List<&2,List<&2,Nat>>,+p10: List<&2,List<&2,Nat>>,+p11: Nat,+p12: Nat,+p13: Nat,+p14: Bool,+p15: Nat,+p16: List<&2,List<&2,Nat>>,+p17: List<&2,List<&2,Nat>>,+p18: List<&2,List<&2,Nat>>,+p19: List<&2,List<&2,Nat>>,+p20: List<&2,List<&2,Nat>>,+p21: Bool,+p22: Nat,+p23: List<&2,List<&2,Nat>>,+p24: Nat,+p25: Bool, +ok: {G.eval(Requires.entry(),C.inputs(p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25),S.Exact{}) == S.bit(True{}) : S.Value}) ->
  N.Holds(N.from_cells(64n,D.Fixed{p3,p8,p14,p15,p21,p23},D.Life{p0,p1,p2,p4,p5,p6,p7,p9,p10,p11,p12,p13,p16,p17,p18,p19,p20,p22},S.bits64(p24),p25)):
  over(entry_by(64n),Requires.entry(),C.inputs(p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25),N.from_cells(64n,D.Fixed{p3,p8,p14,p15,p21,p23},D.Life{p0,p1,p2,p4,p5,p6,p7,p9,p10,p11,p12,p13,p16,p17,p18,p19,p20,p22},S.bits64(p24),p25),entry_same(),asked_by(64n,p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25),ok)

def after(+c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +ok: N.Holds(N.from_cells(64n,c,l,x,on))) ->
  {S.Good{D.record(c,D.final(c,l,x,on))} == Q.guard_src(S.Exact{},S.Good{D.record(c,l)},S.word(x),S.bit(on),S.blank(),S.blank(),S.blank(),S.blank(),S.blank()) : S.Value}:
  %Y.words_of_64(S.Exact{},S.Good{D.record(c,l)},S.word(x),S.bit(on),S.blank(),S.blank(),S.blank(),S.blank(),S.blank()) : {S.Good{D.record(c,D.final(c,l,x,on))} == _ : S.Value}
  Y.reached(64n,c,l,x,on,N.in_cells(64n,c,l,x,on,ok),N.next_change(64n,c,l,x,on,ok),yes => N.fits(64n,c,l,x,on,ok,yes),N.symbol_there(64n,c,l,x,on,ok))

def final_state(+p0: List<&2,List<&2,Nat>>,+p1: List<&2,List<&2,Nat>>,+p2: List<&2,List<&2,Nat>>,+p3: List<&2,List<&2,Nat>>,+p4: Nat,+p5: Nat,+p6: List<&2,List<&2,Nat>>,+p7: List<&2,List<&2,Nat>>,+p8: List<&2,List<&2,Nat>>,+p9: List<&2,List<&2,Nat>>,+p10: List<&2,List<&2,Nat>>,+p11: Nat,+p12: Nat,+p13: Nat,+p14: Bool,+p15: Nat,+p16: List<&2,List<&2,Nat>>,+p17: List<&2,List<&2,Nat>>,+p18: List<&2,List<&2,Nat>>,+p19: List<&2,List<&2,Nat>>,+p20: List<&2,List<&2,Nat>>,+p21: Bool,+p22: Nat,+p23: List<&2,List<&2,Nat>>,+p24: Nat,+p25: Bool, +ok: {G.eval(Requires.entry(),C.inputs(p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25),S.Exact{}) == S.bit(True{}) : S.Value}) ->
  {S.Good{D.record(D.Fixed{p3,p8,p14,p15,p21,p23},D.final(D.Fixed{p3,p8,p14,p15,p21,p23},D.Life{p0,p1,p2,p4,p5,p6,p7,p9,p10,p11,p12,p13,p16,p17,p18,p19,p20,p22},S.bits64(p24),p25))} == Model.run(p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25) : S.Value}:
  %Equal.sym(S.Value,Model.run(p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25),Q.guard_src(S.Exact{},S.Good{D.record(D.Fixed{p3,p8,p14,p15,p21,p23},D.Life{p0,p1,p2,p4,p5,p6,p7,p9,p10,p11,p12,p13,p16,p17,p18,p19,p20,p22})},S.word(S.bits64(p24)),S.bit(p25),S.blank(),S.blank(),S.blank(),S.blank(),S.blank()),Tie.linked_source(p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25)) :
    {S.Good{D.record(D.Fixed{p3,p8,p14,p15,p21,p23},D.final(D.Fixed{p3,p8,p14,p15,p21,p23},D.Life{p0,p1,p2,p4,p5,p6,p7,p9,p10,p11,p12,p13,p16,p17,p18,p19,p20,p22},S.bits64(p24),p25))} == _ : S.Value}
  after(D.Fixed{p3,p8,p14,p15,p21,p23},D.Life{p0,p1,p2,p4,p5,p6,p7,p9,p10,p11,p12,p13,p16,p17,p18,p19,p20,p22},S.bits64(p24),p25,allowed(p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25,ok))

# With the entry conditions of both callees checked, the update still
# reaches the same state.
def after_checks(+c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +ok: N.Holds(N.from_cells(64n,c,l,x,on))) ->
  {S.Good{D.record(c,D.final(c,l,x,on))} == H.guard_src(S.Exact{},S.Good{D.record(c,l)},S.word(x),S.bit(on),S.blank(),S.blank(),S.blank(),S.blank(),S.blank()) : S.Value}:
  %H.words_of_64(S.Exact{},S.Good{D.record(c,l)},S.word(x),S.bit(on),S.blank(),S.blank(),S.blank(),S.blank(),S.blank()) : {S.Good{D.record(c,D.final(c,l,x,on))} == _ : S.Value}
  H.reached(64n,c,l,x,on,N.in_cells(64n,c,l,x,on,ok),N.next_change(64n,c,l,x,on,ok),yes => N.fits(64n,c,l,x,on,ok,yes),N.symbol_there(64n,c,l,x,on,ok))

def joined(+a: S.Value, +b: S.Value, +x: S.Value, +y: S.Value, +end: S.Value, +one: {a == x : S.Value}, +two: {b == y : S.Value},
           +left: {end == x : S.Value}, +right: {end == y : S.Value}) -> {a == b : S.Value}:
  Equal.trans(S.Value,a,x,b,one,Equal.trans(S.Value,x,end,b,Equal.sym(S.Value,end,x,left),Equal.trans(S.Value,end,y,b,right,Equal.sym(S.Value,b,y,two))))

def calls_checked(+p0: List<&2,List<&2,Nat>>,+p1: List<&2,List<&2,Nat>>,+p2: List<&2,List<&2,Nat>>,+p3: List<&2,List<&2,Nat>>,+p4: Nat,+p5: Nat,+p6: List<&2,List<&2,Nat>>,+p7: List<&2,List<&2,Nat>>,+p8: List<&2,List<&2,Nat>>,+p9: List<&2,List<&2,Nat>>,+p10: List<&2,List<&2,Nat>>,+p11: Nat,+p12: Nat,+p13: Nat,+p14: Bool,+p15: Nat,+p16: List<&2,List<&2,Nat>>,+p17: List<&2,List<&2,Nat>>,+p18: List<&2,List<&2,Nat>>,+p19: List<&2,List<&2,Nat>>,+p20: List<&2,List<&2,Nat>>,+p21: Bool,+p22: Nat,+p23: List<&2,List<&2,Nat>>,+p24: Nat,+p25: Bool, +ok: {G.eval(Requires.entry(),C.inputs(p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25),S.Exact{}) == S.bit(True{}) : S.Value}) ->
  {G.eval(Checks.checked(),C.inputs(p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25),S.Exact{}) == G.eval(C.tree(),C.inputs(p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25),S.Exact{}) : S.Value}:
  +c : D.Fixed = D.Fixed{p3,p8,p14,p15,p21,p23}
  +l : D.Life = D.Life{p0,p1,p2,p4,p5,p6,p7,p9,p10,p11,p12,p13,p16,p17,p18,p19,p20,p22}
  +held : N.Holds(N.from_cells(64n,c,l,S.bits64(p24),p25)) = allowed(p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25,ok)
  joined(G.eval(Checks.checked(),C.inputs(p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25),S.Exact{}),G.eval(C.tree(),C.inputs(p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25),S.Exact{}),
    H.guard_src(S.Exact{},S.Good{D.record(c,l)},S.word(S.bits64(p24)),S.bit(p25),S.blank(),S.blank(),S.blank(),S.blank(),S.blank()),
    Q.guard_src(S.Exact{},S.Good{D.record(c,l)},S.word(S.bits64(p24)),S.bit(p25),S.blank(),S.blank(),S.blank(),S.blank(),S.blank()),
    S.Good{D.record(c,D.final(c,l,S.bits64(p24),p25))},
    Checks.evaluated(p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25,S.Exact{}),Tie.evaluated(p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25,S.Exact{}),
    after_checks(c,l,S.bits64(p24),p25,held),after(c,l,S.bits64(p24),p25,held))

# One evaluation of the whole tree is too long for the kernel.
def translation(+p0: List<&2,List<&2,Nat>>,+p1: List<&2,List<&2,Nat>>,+p2: List<&2,List<&2,Nat>>,+p3: List<&2,List<&2,Nat>>,+p4: Nat,+p5: Nat,+p6: List<&2,List<&2,Nat>>,+p7: List<&2,List<&2,Nat>>,+p8: List<&2,List<&2,Nat>>,+p9: List<&2,List<&2,Nat>>,+p10: List<&2,List<&2,Nat>>,+p11: Nat,+p12: Nat,+p13: Nat,+p14: Bool,+p15: Nat,+p16: List<&2,List<&2,Nat>>,+p17: List<&2,List<&2,Nat>>,+p18: List<&2,List<&2,Nat>>,+p19: List<&2,List<&2,Nat>>,+p20: List<&2,List<&2,Nat>>,+p21: Bool,+p22: Nat,+p23: List<&2,List<&2,Nat>>,+p24: Nat,+p25: Bool) ->
  {Model.run(p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25) == G.eval(C.tree(),C.inputs(p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25),S.Exact{}) : S.Value}:
  Tie.translation(p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25)

def L.set_live(roots,cells,frames,keys,clock,globals,bits,words,holders,holding,groups,live,grown,epoch,discovery,island,local,nearby,dirty,marked,slots,worker,mutated,places,x,on,ok):
  Equal.sym(S.Value,S.Good{D.record(D.Fixed{keys,holders,discovery,island,worker,places},D.final(D.Fixed{keys,holders,discovery,island,worker,places},D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated},S.bits64(x),on))},Model.run(roots,cells,frames,keys,clock,globals,bits,words,holders,holding,groups,live,grown,epoch,discovery,island,local,nearby,dirty,marked,slots,worker,mutated,places,x,on),final_state(roots,cells,frames,keys,clock,globals,bits,words,holders,holding,groups,live,grown,epoch,discovery,island,local,nearby,dirty,marked,slots,worker,mutated,places,x,on,ok))

def L.scannable(roots,cells,frames,keys,clock,globals,bits,words,holders,holding,groups,live,grown,epoch,discovery,island,local,nearby,dirty,marked,slots,worker,mutated,places,x,on,after,ok,valid):
  %final_state(roots,cells,frames,keys,clock,globals,bits,words,holders,holding,groups,live,grown,epoch,discovery,island,local,nearby,dirty,marked,slots,worker,mutated,places,x,on,ok) : {M.scanned(_,after) == S.bit(True{}) : S.Value}
  +c : D.Fixed = D.Fixed{keys,holders,discovery,island,worker,places}
  +l : D.Life = D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}
  M.checked(after,c,D.final(c,l,S.bits64(x),on),
    M.final(after,c,l,S.bits64(x),on,M.opened(after,c,l,valid),N.there(64n,c,l,S.bits64(x),on,allowed(roots,cells,frames,keys,clock,globals,bits,words,holders,holding,groups,live,grown,epoch,discovery,island,local,nearby,dirty,marked,slots,worker,mutated,places,x,on,ok))))

def Safety.total(roots,cells,frames,keys,clock,globals,bits,words,holders,holding,groups,live,grown,epoch,discovery,island,local,nearby,dirty,marked,slots,worker,mutated,places,x,on,allowed):
  (D.record(D.Fixed{keys,holders,discovery,island,worker,places},D.final(D.Fixed{keys,holders,discovery,island,worker,places},D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated},S.bits64(x),on)),L.set_live(roots,cells,frames,keys,clock,globals,bits,words,holders,holding,groups,live,grown,epoch,discovery,island,local,nearby,dirty,marked,slots,worker,mutated,places,x,on,allowed))

def Safety.satisfiable():
  ([[0n]],([[0n]],(Nil{},([[0n]],(0n,(0n,([[0n]],([[0n]],(Nil{},([[0n]],([[0n]],(0n,(0n,(0n,(False{},(0n,([[0n]],([[0n]],(Nil{},(Nil{},(Nil{},(False{},(0n,(Nil{},(0n,(True{},{==}))))))))))))))))))))))))))

def Safety.calls(p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25,allowed):
  calls_checked(p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25,allowed)
