import Base
import ./Capture.bend as C
import ./CloneGraph.bend as H
import ./CloneRule.bend as R
import ./CloneCases.bend as K
import ./Goose.bend as G
import ./ImageTypeRule.bend as X
import ./Requires.bend as Q
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeClass.bend as D

# A two-element tuple. The first field is an owning array. The second
# has a live size entry but no image or clone entry. Visiting it would
# change the expected table even if the Boolean answer were identical.
def nodes(end: Nat) -> List<&2,List<&2,Nat>>:
  [[0n,0n,0n,0n,0n,0n,1n,0n,0n,0n,1n],
   [0n,0n,0n,0n,0n,0n,end,0n,0n,0n,2n]]

def tuple() -> List<&2,Nat>:
  [13n,0n,0n,0n,0n]

def array() -> List<&2,Nat>:
  [5n,2n,1n,0n,0n,0n,0n,0n,0n,3n]

def memo(row: List<&2,Nat>,key: Nat,bits: Nat) -> List<&2,Nat>:
  S.set_cell(S.set_cell(row,24n,key),25n,bits)

def sibling() -> List<&2,Nat>:
  memo([3n],2n,1n)

def types() -> List<&2,List<&2,Nat>>:
  [tuple(),array(),sibling()]

def above() -> List<&2,List<&2,Nat>>:
  [memo(tuple(),0n,4n),array(),sibling()]

def filled() -> List<&2,List<&2,Nat>>:
  [memo(tuple(),0n,4n),memo(array(),1n,4n),sibling()]

# Check the archived entry condition independently of the result path.
# The closing i32 link in the nonempty tuple is tested with compact
# naturals in clone_conditions.py.
def entry(xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,d: Nat) -> S.Value:
  G.eval(Q.entry(),C.inputs(xs,ys,0n,d),S.Exact{})

def ranked() -> S.Value:
  entry(nodes(Z.mask(32n)),types(),0n)

def ranked_limit() -> S.Value:
  entry(nodes(Z.mask(32n)),types(),64n)

def ranked_cutoff() -> S.Value:
  entry(nodes(Z.mask(32n)),types(),65n)

def array_path() -> {entry([],[[5n,1n],[3n]],0n) == S.bit(True{}) : S.Value}:
  {==}

# An early success would skip the sibling cycle. The structural
# condition still rejects it when clone descent is enabled.
def rejected(a: Bool,+b: Bool) ->
  {S.bit(Bool.and(a,Bool.and(b,Bool.and(b,False{})))) == S.bit(False{}) : S.Value}:
  match a b:
    case False{} _: {==}
    case True{} False{}: {==}
    case True{} True{}: {==}

def looping(+sub: S.Schedule) ->
  {S.bit(H.valid(S.Query{S.passes(3n,sub)},1n,nodes(1n),types(),D.At{0n},64n)) == S.bit(False{}) : S.Value}:
  rejected(H.valid(sub,1n,nodes(1n),types(),D.At{1n},65n),
           H.valid(sub,1n,nodes(1n),types(),D.At{2n},65n))

def rejected_entry(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+s: S.Schedule,
                   plan: {s == R.plan(xs,ys) : S.Schedule},
                   invalid: {S.bit(H.valid(s,1n,xs,ys,D.At{0n},64n)) == S.bit(False{}) : S.Value}) ->
  {entry(xs,ys,64n) == S.bit(False{}) : S.Value}:
  %plan : {S.bit(H.valid(_,1n,xs,ys,D.At{0n},64n)) == S.bit(False{}) : S.Value}
  invalid

def schedule(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+n: Nat,
             keys: {1n+n == S.clone_budget(S.rows(ys)) : Nat},links: {3n == 1n+S.rows(xs) : Nat}) ->
  {S.Query{S.passes(3n,S.schedule(n,3n))} == R.plan(xs,ys) : S.Schedule}:
  %keys : {S.Query{S.passes(3n,S.schedule(n,3n))} == S.schedule(_,1n+S.rows(xs)) : S.Schedule}
  %links : {S.Query{S.passes(3n,S.schedule(n,3n))} == S.schedule(1n+n,_) : S.Schedule}
  {==}

def cycle() -> {entry(nodes(1n),types(),64n) == S.bit(False{}) : S.Value}:
  +sub = S.schedule(68n,3n)
  rejected_entry(nodes(1n),types(),S.Query{S.passes(3n,sub)},schedule(nodes(1n),types(),68n,{==},{==}),looping(sub))

# Even after cutoff the image query requires a valid path.
def image_cycle() -> {entry([],[[5n,0n]],65n) == S.bit(False{}) : S.Value}:
  {==}

# Leave the unused final link arbitrary. These laws hold in particular
# for the usual all-ones i32 terminator.
def select(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+d: Nat,
           ready: {s == K.plan(s) : S.Schedule},inside: {X.outside(0n,ys) == False{} : Bool},
           valid: K.Valid(ys,0n),cold: K.Miss(ys,0n)) ->
  {K.reply(s,xs,ys,0n,d) == K.after(s,xs,0n,d,K.image(xs,ys,0n)) : X.Reply}:
  K.selected(s,xs,ys,0n,d,None{},ready,inside,valid,cold)

# Keep the shifted pair symbolic instead of expanding 2^19 successors.
def publish(+r: X.Reply,+ys: List<&2,List<&2,Nat>>,same: {r == X.Flagged{True{},ys} : X.Reply},
            inside: {Nat.is_lt(0n,S.rows(ys)) == True{} : Bool}) ->
  {K.publish(0n,r) == X.Flagged{True{},R.changed(ys,0n,True{})} : X.Reply}:
  +v : X.Reply = X.Flagged{True{},R.changed(ys,0n,True{})}
  %Equal.sym(X.Reply,r,X.Flagged{True{},ys},same) : {K.publish(0n,_) == v : X.Reply}
  %Equal.sym(Bool,Nat.is_lt(0n,S.rows(ys)),True{},inside) : {Bool.pick(X.Reply,_,v,X.Failed{}) == v : X.Reply}
  {==}

def root_case(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+zs: List<&2,List<&2,Nat>>,
              ready: {s == K.plan(s) : S.Schedule},inside: {X.outside(0n,ys) == False{} : Bool},
              valid: K.Valid(ys,0n),cold: K.Miss(ys,0n),
              same: {K.decision(s,xs,0n,0n,K.image(xs,ys,0n)) == X.Flagged{True{},zs} : X.Reply},
              live: {Nat.is_lt(0n,S.rows(zs)) == True{} : Bool}) ->
  {K.reply(s,xs,ys,0n,0n) == X.Flagged{True{},R.changed(zs,0n,True{})} : X.Reply}:
  +img = K.image(xs,ys,0n)
  +r = K.decision(s,xs,0n,0n,img)
  +out : X.Reply = X.Flagged{True{},R.changed(zs,0n,True{})}
  +body = K.after(s,xs,0n,0n,img)
  Equal.trans(X.Reply,K.reply(s,xs,ys,0n,0n),body,out,
    select(s,xs,ys,0n,ready,inside,valid,cold),
    Equal.trans(X.Reply,body,K.publish(0n,r),out,K.zero(s,xs,0n,img),publish(r,zs,same,live)))

def root(+end: Nat) ->
  {K.reply(R.plan(nodes(end),types()),nodes(end),types(),0n,0n) ==
   X.Flagged{True{},R.changed(filled(),0n,True{})} : X.Reply}:
  root_case(R.plan(nodes(end),types()),nodes(end),types(),filled(),
            K.full(nodes(end),types()),{==},{==},{==},{==},{==})

def boundary_case(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+zs: List<&2,List<&2,Nat>>,
                  ready: {s == K.plan(s) : S.Schedule},inside: {X.outside(0n,ys) == False{} : Bool},
                  valid: K.Valid(ys,0n),cold: K.Miss(ys,0n),
                  same: {K.decision(s,xs,0n,64n,K.image(xs,ys,0n)) == X.Flagged{True{},zs} : X.Reply}) ->
  {K.reply(s,xs,ys,0n,64n) == X.Flagged{True{},zs} : X.Reply}:
  +img = K.image(xs,ys,0n)
  +body = K.after(s,xs,0n,64n,img)
  +out : X.Reply = X.Flagged{True{},zs}
  Equal.trans(X.Reply,K.reply(s,xs,ys,0n,64n),body,out,
    select(s,xs,ys,64n,ready,inside,valid,cold),
    Equal.trans(X.Reply,body,K.decision(s,xs,0n,64n,img),out,K.limit(s,xs,0n,img),same))

# At exactly 64 the first child is queried at depth 65. Its image
# entry changes, but neither clone entry is eligible for publication.
def boundary(+end: Nat) ->
  {K.reply(R.plan(nodes(end),types()),nodes(end),types(),0n,64n) == X.Flagged{True{},filled()} : X.Reply}:
  boundary_case(R.plan(nodes(end),types()),nodes(end),types(),filled(),
                K.full(nodes(end),types()),{==},{==},{==},{==})

def cutoff_case(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+zs: List<&2,List<&2,Nat>>,
                ready: {s == K.plan(s) : S.Schedule},inside: {X.outside(0n,ys) == False{} : Bool},
                valid: K.Valid(ys,0n),cold: K.Miss(ys,0n),
                same: {K.image(xs,ys,0n) == X.Flagged{False{},zs} : X.Reply}) ->
  {K.reply(s,xs,ys,0n,65n) == X.Flagged{True{},zs} : X.Reply}:
  +body = K.after(s,xs,0n,65n,K.image(xs,ys,0n))
  +out : X.Reply = X.Flagged{True{},zs}
  Equal.trans(X.Reply,K.reply(s,xs,ys,0n,65n),body,out,
    select(s,xs,ys,65n,ready,inside,valid,cold),
    %Equal.sym(X.Reply,K.image(xs,ys,0n),X.Flagged{False{},zs},same) :
      {K.after(s,xs,0n,65n,_) == out : X.Reply}
    K.late(s,xs,zs,0n,False{}))

# At 65 the image call still publishes false. No field is visited.
def cutoff(+end: Nat) ->
  {K.reply(R.plan(nodes(end),types()),nodes(end),types(),0n,65n) == X.Flagged{True{},above()} : X.Reply}:
  cutoff_case(R.plan(nodes(end),types()),nodes(end),types(),above(),
              K.full(nodes(end),types()),{==},{==},{==},{==})
