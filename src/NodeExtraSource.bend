import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./Model.bend as Model
import ./NodeExtraModel.bend as M
import ./ProbeWalk.bend as W
import ./RowPush.bend as P
import ./Semantics.bend as S

# Equal continuations after a value has been computed.
def named(v: S.Value, -f: @+v:S.Value -> S.Value, -g: @+v:S.Value -> S.Value, same: @+a:S.Atom -> {f(S.Good{a}) == g(S.Good{a}) : S.Value}) ->
  {S.bind(v,f) == S.bind(v,g) : S.Value}:
  match v:
    case S.Fault{}: {==}
    case S.Good{+a}: same(a)

def chained(v: S.Value, -f: @+v:S.Value -> S.Value, -g: @+v:S.Value -> S.Value, same: @+a:S.Atom -> {f(S.Good{a}) == g(S.Good{a}) : S.Value}) ->
  {S.chain(v,f) == S.chain(v,g) : S.Value}:
  match v:
    case S.Fault{}: {==}
    case S.Good{+a}: same(a)

def walked(n: Nat, +r: S.Value, +key: S.Value, +m: S.Value, +v: S.Value) -> {Model.walk1(n,r,key,m,v) == W.walk(n,r,key,m,v,S.Exact{}) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      %walked(k,r,key,m,W.step(m,v,S.Exact{})) : {Model.walk1(1n+k,r,key,m,v) == W.round(r,key,m,v,S.Exact{},_) : S.Value}
      {==}

def searched(+r: S.Value, +key: S.Value) -> {Model.fn21108(r,key) == M.probe(False{},r,key) : S.Value}:
  +m = M.mask(r)
  +v = M.hash(key,m)
  %walked(S.visits(S.member(r,6n)),r,key,m,v) : {Model.fn21108(r,key) == S.seq(r,S.seq(key,S.seq(m,S.seq(v,_)))) : S.Value}
  {==}

def entered(+r: S.Value, +row: S.Value, +i: S.Value) ->
  {S.chain(S.choose(M.negative(row),S.chain(M.store(r,6n,Model.fn21108(r,S.widen32(S.member(row,0n))),i),+r => r),r),+r => r) == M.entered(False{},r,row,i) : S.Value}:
  %searched(r,S.widen32(S.member(row,0n))) :
    {S.chain(S.choose(M.negative(row),S.chain(M.store(r,6n,Model.fn21108(r,S.widen32(S.member(row,0n))),i),+r => r),r),+r => r) ==
     S.chain(S.choose(M.negative(row),S.chain(M.store(r,6n,_,i),+r => r),r),+r => r) : S.Value}
  {==}

def picked(+c: S.Value, +x: S.Value, +y: S.Value, +z: S.Value, same: {x == y : S.Value}) -> {S.choose(c,x,z) == S.choose(c,y,z) : S.Value}:
  %same : {S.choose(c,x,z) == S.choose(c,_,z) : S.Value} {==}

def turned(+x: S.Value, +y: S.Value, -f: @+v:S.Value -> S.Value, -g: @+v:S.Value -> S.Value, same: {x == y : S.Value},
           rest: @+a:S.Atom -> {f(S.Good{a}) == g(S.Good{a}) : S.Value}) -> {S.chain(x,f) == S.chain(y,g) : S.Value}:
  %same : {S.chain(x,f) == S.chain(_,g) : S.Value}
  chained(x,f,g,rest)

def visited(n: Nat, +r: S.Value, +id: S.Value, +size: S.Value, +i: S.Value) -> {Model.place549_0(n,r,id,size,i) == M.rounds(n,False{},r,i) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      +row = S.apply(~S.index,S.member(r,8n),i)
      picked(M.remaining(r,i),
        S.chain(S.bind(row,+row => S.chain(S.choose(M.negative(row),S.chain(M.store(r,6n,Model.fn21108(r,S.widen32(S.member(row,0n))),i),+r => r),r),+r => r)),
          +r => S.bind(M.following(i),+i => Model.place549_0(k,r,id,size,i))),
        S.chain(S.bind(row,+row => M.entered(False{},r,row,i)),+r => S.bind(M.following(i),+i => M.rounds(k,False{},r,i))),r,
        turned(S.bind(row,+row => S.chain(S.choose(M.negative(row),S.chain(M.store(r,6n,Model.fn21108(r,S.widen32(S.member(row,0n))),i),+r => r),r),+r => r)),
          S.bind(row,+row => M.entered(False{},r,row,i)),
          +r => S.bind(M.following(i),+i => Model.place549_0(k,r,id,size,i)),+r => S.bind(M.following(i),+i => M.rounds(k,False{},r,i)),
          named(row,+row => S.chain(S.choose(M.negative(row),S.chain(M.store(r,6n,Model.fn21108(r,S.widen32(S.member(row,0n))),i),+r => r),r),+r => r),
            +row => M.entered(False{},r,row,i),+a => entered(r,S.Good{a},i)),
          +b => named(M.following(i),+i => Model.place549_0(k,S.Good{b},id,size,i),+i => M.rounds(k,False{},S.Good{b},i),
            +c => visited(k,S.Good{b},id,size,S.Good{c}))))

def refilled(+r: S.Value, +id: S.Value, +size: S.Value) ->
  {S.chain(S.bind(S.word(0n),+i => Model.place549_0(S.visits(S.member(r,8n)),r,id,size,i)),+r => r) == M.refilled(False{},r) : S.Value}:
  %visited(S.visits(S.member(r,8n)),r,id,size,S.word(0n)) :
    {S.chain(S.bind(S.word(0n),+i => Model.place549_0(S.visits(S.member(r,8n)),r,id,size,i)),+r => r) == S.chain(_,+r => r) : S.Value}
  {==}

def rebuild(+r: S.Value, +id: S.Value) -> S.Value:
  S.bind(M.capacity(r),+size => S.chain(M.cleared(r),+r => S.chain(M.larger(r,6n,size),+r =>
    S.chain(S.bind(S.word(0n),+i => Model.place549_0(S.visits(S.member(r,8n)),r,id,size,i)),+r => r))))

def rebuilt(+r: S.Value, +id: S.Value) -> {rebuild(r,id) == M.rebuilt(False{},r) : S.Value}:
  named(M.capacity(r),
    +size => S.chain(M.cleared(r),+r => S.chain(M.larger(r,6n,size),+r =>
      S.chain(S.bind(S.word(0n),+i => Model.place549_0(S.visits(S.member(r,8n)),r,id,size,i)),+r => r))),
    +size => S.chain(M.cleared(r),+r => S.chain(M.larger(r,6n,size),+r => M.refilled(False{},r))),
    +s => chained(M.cleared(r),
      +r => S.chain(M.larger(r,6n,S.Good{s}),+r => S.chain(S.bind(S.word(0n),+i => Model.place549_0(S.visits(S.member(r,8n)),r,id,S.Good{s},i)),+r => r)),
      +r => S.chain(M.larger(r,6n,S.Good{s}),+r => M.refilled(False{},r)),
      +a => chained(M.larger(S.Good{a},6n,S.Good{s}),
        +r => S.chain(S.bind(S.word(0n),+i => Model.place549_0(S.visits(S.member(r,8n)),r,id,S.Good{s},i)),+r => r),
        +r => M.refilled(False{},r),+b => refilled(S.Good{b},id,S.Good{s}))))

def key(+id: S.Value) -> S.Value:
  S.apply(~S.narrow,S.word(64n),id)

def record(+r: S.Value, +id: S.Value) -> S.Value:
  S.bind(S.length(S.member(r,8n)),+row => S.chain(M.store(r,6n,Model.fn21108(r,key(id)),row),+r =>
    S.chain(M.append(r,id),+r => S.chain(M.counted(r),+r => M.finished(row,r)))))

def recorded(+r: S.Value, +id: S.Value) -> {record(r,id) == M.recorded(False{},r,id,key(id)) : S.Value}:
  %searched(r,key(id)) : {record(r,id) == S.bind(S.length(S.member(r,8n)),+row => S.chain(M.store(r,6n,_,row),+r =>
    S.chain(M.append(r,id),+r => S.chain(M.counted(r),+r => M.finished(row,r))))) : S.Value}
  {==}

def insert(+r: S.Value, +id: S.Value) -> S.Value:
  S.chain(S.choose(M.crowded(r),rebuild(r,id),r),+r => record(r,id))

def inserted(+r: S.Value, +id: S.Value) -> {insert(r,id) == M.inserted(False{},r,id,key(id)) : S.Value}:
  turned(S.choose(M.crowded(r),rebuild(r,id),r),S.choose(M.crowded(r),M.rebuilt(False{},r),r),
    +r => record(r,id),+r => M.recorded(False{},r,id,key(id)),picked(M.crowded(r),rebuild(r,id),M.rebuilt(False{},r),r,rebuilt(r,id)),
    +a => recorded(S.Good{a},id))

# The generated model is the unchecked program.
def modelled(+r: S.Value, +id: S.Value) -> {Model.fn21221(r,id) == M.whole(False{},r,id,key(id)) : S.Value}:
  +ge = S.binary(S.SignedGe{},S.Exact{},id,S.word(0n))
  +gt = S.binary(S.SignedGt{},S.Exact{},S.length(S.member(r,6n)),S.word(0n))
  %searched(r,key(id)) : {Model.fn21221(r,id) == S.seq(r,S.seq(id,S.choose(ge,M.indexed(r,id),S.choose(gt,
    S.bind(S.apply(~S.column,S.member(r,6n),S.apply(~S.pair,_,S.word(0n))),+entry => M.known(entry,r,M.inserted(False{},r,id,key(id)))),M.inserted(False{},r,id,key(id)))))) : S.Value}
  %inserted(r,id) : {Model.fn21221(r,id) == S.seq(r,S.seq(id,S.choose(ge,M.indexed(r,id),S.choose(gt,
    S.bind(S.apply(~S.column,S.member(r,6n),S.apply(~S.pair,Model.fn21108(r,key(id)),S.word(0n))),+entry => M.known(entry,r,_)),_)))) : S.Value}
  {==}
