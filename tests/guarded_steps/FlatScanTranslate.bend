import Base
import ./Capture.bend as C
import ./FlatScanAccepted.bend as A
import ./FlatScanArmRegion.bend as B
import ./FlatScanBadDeclaration.bend as L
import ./FlatScanBadKey.bend as Y
import ./FlatScanBadSize.bend as T
import ./FlatScanClassify.bend as J
import ./FlatScanEntry.bend as E
import ./FlatScanFold.bend as F
import ./FlatScanHits.bend as H
import ./FlatScanMemoSource.bend as Q
import ./FlatScanPlain.bend as P
import ./FlatScanPlainCases.bend as V
import ./FlatScanRegion.bend as R
import ./FlatScanRule.bend as Z
import ./FlatScanSkip.bend as U
import ./FlatScanSourceCases.bend as W
import ./Goose.bend as G
import ./ImageTypeRule.bend as X
import ./Model.bend as M
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./StorageGraph.bend as I
import ./TailRule.bend as K

def hit(+xs: K.Rows(),+ys: K.Rows(),+id: Nat,+v: D.Class,key: A.Valid(K.Plain{S.Exact{}},ys,S.bits64(id)),
        stored: {Q.cache(ys,S.bits64(id)) == Some{v} : Maybe<&2,D.Class>}) ->
  {M.run(xs,ys,id) == G.eval(C.tree(),C.inputs(xs,ys,id),S.Exact{}) : S.Value}:
  (valid,fits) = key
  H.lowered(xs,ys,id,v,valid,fits,stored)

def other(+xs: K.Rows(),+ys: K.Rows(),+id: Nat,empty: A.EmptySlot(K.Plain{S.Exact{}},ys,S.bits64(id)),
          fail: {A.kind(ys,S.bits64(id)) == False{} : Bool}) ->
  {M.run(xs,ys,id) == G.eval(C.tree(),C.inputs(xs,ys,id),S.Exact{}) : S.Value}:
  ((allowed,fits),miss) = empty
  +valid : {X.outside(S.bits64(id),ys) == False{} : Bool} = allowed
  +inside = I.inside(S.bits64(id),ys,valid)
  U.skipped(xs,ys,ys,id,valid,inside,fits,miss,U.bypass(xs,ys,id,inside,fail))

def failed(+xs: K.Rows(),+ys: K.Rows(),+id: Nat,row: A.Struct(K.Plain{S.Exact{}},xs,ys,S.bits64(id)),
           bad: {X.classify(xs,ys,S.bits64(id),S.Exact{}) == D.Failed{} : D.Reply}) ->
  {M.run(xs,ys,id) == G.eval(C.tree(),C.inputs(xs,ys,id),S.Exact{}) : S.Value}:
  (((valid,fits),miss),eight,_) = row
  T.agree(xs,ys,id,valid,fits,miss,eight,bad)

def skip(+xs: K.Rows(),+ys: K.Rows(),+id: Nat,+zs: K.Rows(),+c: D.Class,
         row: A.Struct(K.Plain{S.Exact{}},xs,ys,S.bits64(id)),
         sized: A.Size(K.Plain{S.Exact{}},xs,ys,S.bits64(id),c,zs),
         negative: {Nat.is_eq(D.size(c),1n) == False{} : Bool}) ->
  {M.run(xs,ys,id) == G.eval(C.tree(),C.inputs(xs,ys,id),S.Exact{}) : S.Value}:
  (((allowed,fits),miss),eight,_) = row
  +valid : {X.outside(S.bits64(id),ys) == False{} : Bool} = allowed
  +i = S.bits64(id)
  +inside = I.inside(i,ys,valid)
  U.skipped(xs,ys,zs,id,valid,inside,fits,miss,
    J.negative(xs,ys,zs,i,c,inside,eight,W.computed(K.Plain{S.Exact{}},xs,ys,i,c,zs,S.Exact{},{==},sized),negative))

# Save the result of the same walk in both readers. A fault prevents
# the write even if earlier fields changed the memo table.
def observed(+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+id: Nat,+a: Z.Action,
             +valid: {X.outside(S.bits64(id),ys) == False{} : Bool},
             +inside: {Nat.is_lt(S.bits64(id),S.rows(ys)) == True{} : Bool},
             +fits: {D.valid_key(S.Exact{},S.bits64(id)) == True{} : Bool},
             +miss: {Q.cache(ys,S.bits64(id)) == None{} : Maybe<&2,D.Class>},
             +one: {E.size(E.record(xs,ys),S.word64(id)) == P.yes(xs,zs) : S.Value},
             go: {G.execute(R.selected(xs,ys,id),R.base(xs,ys,zs,id),S.Exact{}) == F.value(False{},xs,a) : S.Value},
             ran: {E.walk(E.record(xs,ys),E.record(xs,zs),S.word64(id)) == F.value(False{},xs,a) : S.Value}) ->
  {M.run(xs,ys,id) == G.eval(C.tree(),C.inputs(xs,ys,id),S.Exact{}) : S.Value}:
  +out = E.save(S.word64(id),F.value(False{},xs,a))
  +src = G.eval(C.tree(),C.inputs(xs,ys,id),S.Exact{})
  Equal.trans(S.Value,M.run(xs,ys,id),out,src,
    P.model(xs,ys,zs,id,a,valid,inside,fits,miss,one,ran),
    Equal.sym(S.Value,src,out,P.captured(xs,ys,zs,id,a,valid,inside,fits,miss,one,go)))

def Seen(+xs: K.Rows(),+src: S.Value,+model: S.Value) -> Type:
  &a: Z.Action -> {src == F.value(False{},xs,a) : S.Value} & {model == F.value(False{},xs,a) : S.Value}

def both(+xs: K.Rows(),+src: S.Value,+model: S.Value,+a: Z.Action,
         go: {src == F.value(False{},xs,a) : S.Value},
         ran: {model == F.value(False{},xs,a) : S.Value}) ->
  Seen(xs,src,model):
  (a,go,ran)

# Both programs must read the same initial declaration. If it is
# absent, neither program visits the first field or writes the result.
def reads(+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+id: Nat,
          +size: {S.rows(zs) == S.rows(ys) : Nat},
          +present: {Nat.is_lt(S.bits64(id),S.rows(zs)) == True{} : Bool},
          +ok: {Nat.is_lt(R.declaration(zs,S.bits64(id)),S.rows(xs)) == True{} : Bool}) ->
  Seen(xs,G.execute(R.selected(xs,ys,id),R.base(xs,ys,zs,id),S.Exact{}),
          E.walk(E.record(xs,ys),E.record(xs,zs),S.word64(id))):
  both(xs,G.execute(R.selected(xs,ys,id),R.base(xs,ys,zs,id),S.Exact{}),
    E.walk(E.record(xs,ys),E.record(xs,zs),S.word64(id)),
    Z.walk(1n+S.rows(xs),K.Plain{S.Exact{}},xs,zs,R.first(xs,zs,S.bits64(id)),False{}),
    B.plain_source(xs,ys,zs,id,S.Exact{},size,present,ok),
    B.plain(xs,ys,zs,id,size,present,ok))

def decide(+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+id: Nat,
           size: {S.rows(zs) == S.rows(ys) : Nat},
           +present: {Nat.is_lt(S.bits64(id),S.rows(zs)) == True{} : Bool}) ->
  Seen(xs,G.execute(R.selected(xs,ys,id),R.base(xs,ys,zs,id),S.Exact{}),
          E.walk(E.record(xs,ys),E.record(xs,zs),S.word64(id))):
  +i = S.bits64(id)
  V.split(Seen(xs,G.execute(R.selected(xs,ys,id),R.base(xs,ys,zs,id),S.Exact{}),
               E.walk(E.record(xs,ys),E.record(xs,zs),S.word64(id))),Nat.is_lt(R.declaration(zs,i),S.rows(xs)),
    ok => reads(xs,ys,zs,id,size,present,ok),
    missing =>
      +bad = L.cursor(xs,zs,i,present,missing)
      both(xs,G.execute(R.selected(xs,ys,id),R.base(xs,ys,zs,id),S.Exact{}),
        E.walk(E.record(xs,ys),E.record(xs,zs),S.word64(id)),Z.Fault{},
        L.source(xs,ys,zs,id,S.Exact{},bad),L.model(xs,ys,zs,id,bad)))

def supply(+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+id: Nat,
           +valid: {X.outside(S.bits64(id),ys) == False{} : Bool},
           +inside: {Nat.is_lt(S.bits64(id),S.rows(ys)) == True{} : Bool},
           +fits: {D.valid_key(S.Exact{},S.bits64(id)) == True{} : Bool},
           +miss: {Q.cache(ys,S.bits64(id)) == None{} : Maybe<&2,D.Class>},
           +one: {E.size(E.record(xs,ys),S.word64(id)) == P.yes(xs,zs) : S.Value},
           matched: Seen(xs,G.execute(R.selected(xs,ys,id),R.base(xs,ys,zs,id),S.Exact{}),
                        E.walk(E.record(xs,ys),E.record(xs,zs),S.word64(id)))) ->
  {M.run(xs,ys,id) == G.eval(C.tree(),C.inputs(xs,ys,id),S.Exact{}) : S.Value}:
  (+a,go,ran) = matched
  observed(xs,ys,zs,id,a,valid,inside,fits,miss,one,go,ran)

def scan(+xs: K.Rows(),+ys: K.Rows(),+id: Nat,+zs: K.Rows(),
         row: A.Struct(K.Plain{S.Exact{}},xs,ys,S.bits64(id)),
         sized: A.Size(K.Plain{S.Exact{}},xs,ys,S.bits64(id),D.Class1{},zs)) ->
  {M.run(xs,ys,id) == G.eval(C.tree(),C.inputs(xs,ys,id),S.Exact{}) : S.Value}:
  (((allowed,fits),miss),eight,_) = row
  +valid : {X.outside(S.bits64(id),ys) == False{} : Bool} = allowed
  +i = S.bits64(id)
  +inside = I.inside(i,ys,valid)
  +result = W.computed(K.Plain{S.Exact{}},xs,ys,i,D.Class1{},zs,S.Exact{},{==},sized)
  +size = P.current(xs,ys,zs,i,S.Exact{},D.Class1{},result)
  +present : {Nat.is_lt(i,S.rows(zs)) == True{} : Bool} =
    %Equal.sym(Nat,S.rows(zs),S.rows(ys),size) : {Nat.is_lt(i,_) == True{} : Bool}
    inside
  +one = P.resize(E.record(xs,ys),S.word(i),S.word64(id),P.yes(xs,zs),{==},
    P.positive(xs,ys,zs,i,inside,eight,result))
  supply(xs,ys,zs,id,valid,inside,fits,miss,one,decide(xs,ys,zs,id,size,present))

# Exact source and model agreement, including all faulting paths.
def translation(+xs: K.Rows(),+ys: K.Rows(),+id: Nat) ->
  {M.run(xs,ys,id) == G.eval(C.tree(),C.inputs(xs,ys,id),S.Exact{}) : S.Value}:
  V.cases({M.run(xs,ys,id) == G.eval(C.tree(),C.inputs(xs,ys,id),S.Exact{}) : S.Value},
    S.Exact{},xs,ys,S.bits64(id),
    out => E.agrees(xs,ys,id,out),
    valid => bad => Y.agree(xs,ys,id,valid,bad),
    +v => key => stored => hit(xs,ys,id,v,key,stored),
    empty => fail => other(xs,ys,id,empty,fail),
    row => bad => failed(xs,ys,id,row,bad),
    +zs => +c => row => sized => neg => skip(xs,ys,id,zs,c,row,sized,neg),
    +zs => row => sized => scan(xs,ys,id,zs,row,sized))
