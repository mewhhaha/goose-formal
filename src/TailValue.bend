import Base
import ./BINDINGS.bend as Slot
import ./Goose.bend as G
import ./Semantics.bend as S

# The steps of the tail query on whole values. The source and the model
# both unfold to these functions. They differ only in the nested queries,
# which are parameters here. The source runs them in the environment of the
# call, so each one receives it.
def Call() -> Type:
  @+env: G.Env -> @+r: S.Value -> @+i: S.Value -> S.Value

def Scan() -> Type:
  @+env: G.Env -> @+r: S.Value -> @+j: S.Value -> @+row: S.Value -> S.Value

def Save() -> Type:
  @+env: G.Env -> @+r: S.Value -> @+i: S.Value -> @+b: S.Value -> S.Value

def Then() -> Type:
  @+q: S.Value -> @+r: S.Value -> S.Value

# Every nested query returns an answer and the receiver that it left.
def flow(v: S.Value,next: Then()) -> S.Value:
  S.chain(v,+q => S.bind(S.second(q),+r => next(q,r)))

def bound(v: S.Value,next: @+q: S.Value -> @+r: S.Value -> @+b: S.Value -> S.Value) -> S.Value:
  flow(v,+q => +r => S.bind(S.first(q),+b => next(q,r,b)))

def both(a: S.Value,b: S.Value) -> S.Value:
  S.apply(~S.pair,a,b)

def eq(a: S.Value,k: Nat) -> S.Value:
  S.binary(S.Eq{},S.Exact{},a,S.word(k))

def least(a: S.Value) -> S.Value:
  S.binary(S.SignedGe{},S.Exact{},a,S.word(0n))

def and(a: S.Value,b: S.Value) -> S.Value:
  S.binary(S.And{},S.Exact{},a,b)

def or(a: S.Value,b: S.Value) -> S.Value:
  S.binary(S.Or{},S.Exact{},a,b)

def cell(r: S.Value,i: S.Value,c: Nat) -> S.Value:
  S.apply(~S.column,S.member(r,5n),S.apply(~S.pair,i,S.word(c)))

def node(r: S.Value,j: S.Value,c: Nat) -> S.Value:
  S.apply(~S.column,S.member(r,4n),S.apply(~S.pair,j,S.word(c)))

def plain(v: S.Value) -> S.Value:
  bound(v,+q => +r => +b => both(b,r))

# Mark the record, if its class says that its last field may grow.
def heavy(size: Call(),+env: G.Env,+r: S.Value,+i: S.Value) -> S.Value:
  flow(size(env,r,i),+q => +w => both(eq(S.first(q),2n),w))

def gate(root: S.Value,+r: S.Value,+row: S.Value) -> S.Value:
  and(and(and(eq(cell(r,row,0n),8n),S.invert(root)),least(cell(r,row,3n))),least(cell(r,row,16n)))

def growing(run: Call(),+env: G.Env,+r: S.Value,+k: S.Value) -> S.Value:
  S.choose(and(and(least(k),eq(cell(r,k,0n),5n)),or(eq(cell(r,k,9n),3n),eq(cell(r,k,9n),4n))),
    flow(run(env,r,k),+q => +w => both(S.invert(S.first(q)),w)),both(S.bit(False{}),r))

def nested(child: Call(),+env: G.Env,+r: S.Value,+k: S.Value,+array: S.Value) -> S.Value:
  S.choose(S.invert(array),child(env,r,k),both(S.bit(False{}),r))

def ending(relative: Call(),+env: G.Env,+r: S.Value,+k: S.Value,array: S.Value,rec: S.Value) -> S.Value:
  S.choose(rec,both(S.bit(True{}),r),S.choose(array,relative(env,r,cell(r,k,1n)),both(S.bit(False{}),r)))

def either(relative: Call(),+env: G.Env,+r: S.Value,+i: S.Value,+b: S.Value) -> S.Value:
  flow(relative(env,r,i),+q => +w => S.choose(S.first(q),both(S.bit(True{}),w),both(b,w)))

def linked(first: Call(),second: Call(),+env: G.Env,+r: S.Value,+i: S.Value,+k: S.Value,array: S.Value,rec: S.Value) -> S.Value:
  bound(ending(first,env,r,k,array,rec),+q => +w => +b =>
    plain(either(second,G.Bind{Slot.tail126(),b,G.Bind{Slot.tail0(),w,G.Bind{Slot.tail125(),q,env}}},w,i,b)))

# The first field of the declaration starts the scan. Its answer says
# that every field fits.
def after(scan: Scan(),first: Call(),second: Call(),+env: G.Env,+r: S.Value,+i: S.Value,+row: S.Value,+k: S.Value,
          +array: S.Value,+rec: S.Value) -> S.Value:
  S.choose(or(array,rec),S.bind(S.bit(True{}),+yes => S.bind(node(r,cell(r,row,3n),4n),+j =>
    bound(scan(G.Bind{Slot.tail53(),j,G.Bind{Slot.tail52(),yes,env}},r,j,row),+q => +w => +b =>
      plain(S.choose(b,linked(first,second,G.Bind{Slot.tail52(),b,G.Bind{Slot.tail0(),w,G.Bind{Slot.tail110(),q,G.Bind{Slot.tail53(),j,G.Bind{Slot.tail52(),yes,env}}}}},
        w,i,k,array,rec),both(S.bit(False{}),w)))))),both(S.bit(False{}),r))

def record(run: Call(),child: Call(),scan: Scan(),first: Call(),second: Call(),
           +env: G.Env,+r: S.Value,+i: S.Value,+row: S.Value) -> S.Value:
  S.bind(S.widen32(node(r,cell(r,row,16n),10n)),+k =>
    bound(growing(run,G.Bind{Slot.tail30(),k,env},r,k),+q => +w => +a =>
      bound(nested(child,G.Bind{Slot.tail49(),a,G.Bind{Slot.tail0(),w,G.Bind{Slot.tail48(),q,G.Bind{Slot.tail30(),k,env}}}},w,k,a),+t => +z => +b =>
        plain(after(scan,first,second,
          G.Bind{Slot.tail51(),b,G.Bind{Slot.tail0(),z,G.Bind{Slot.tail50(),t,G.Bind{Slot.tail49(),a,G.Bind{Slot.tail0(),w,G.Bind{Slot.tail48(),q,G.Bind{Slot.tail30(),k,env}}}}}}},
          z,i,row,k,a,b)))))

def inspect(root: Call(),size: Call(),run: Call(),child: Call(),scan: Scan(),first: Call(),second: Call(),
            +env: G.Env,+r: S.Value,+i: S.Value,+row: S.Value) -> S.Value:
  flow(S.choose(gate(root(env,r,i),r,row),heavy(size,env,r,i),both(S.bit(False{}),r)),+q => +w =>
    S.choose(S.first(q),record(run,child,scan,first,second,G.Bind{Slot.tail0(),w,G.Bind{Slot.tail29(),q,env}},w,i,row),both(S.bit(False{}),w)))

def saved(+late: Bool,save: Save(),+env: G.Env,+i: S.Value,v: S.Value) -> S.Value:
  bound(v,+q => +w => +b => S.stage(late,save(G.Bind{Slot.tail6(),b,G.Bind{Slot.tail0(),w,G.Bind{Slot.tail131(),q,env}}},w,i,b),+z => both(b,z)))

def outside(+r: S.Value,+i: S.Value) -> S.Value:
  or(S.binary(S.SignedLt{},S.Exact{},i,S.word(0n)),S.binary(S.SignedGe{},S.Exact{},i,S.length(S.member(r,5n))))

def base(+env: G.Env,+hit: S.Value,+row: S.Value) -> G.Env:
  G.Bind{Slot.tail7(),row,G.Bind{Slot.tail6(),S.bit(False{}),G.Bind{Slot.tail5(),hit,env}}}

# The flags say how a source binding refreshes its slot.
def staged(+early: Bool,+late: Bool,get: Call(),root: Call(),size: Call(),run: Call(),child: Call(),scan: Scan(),first: Call(),second: Call(),save: Save(),
          +env: G.Env,+r: S.Value,+i: S.Value) -> S.Value:
  S.seq(r,S.seq(i,S.choose(outside(r,i),both(S.bit(False{}),r),
    S.stage(early,get(env,r,i),+hit => S.choose(S.binary(S.Ne{},S.Exact{},hit,S.word(0n)),both(eq(hit,2n),r),
      S.bind(S.bind(i,+at => S.second(both(S.apply(~S.index,S.member(r,5n),at),at))),+row =>
        saved(late,save,base(env,hit,row),i,inspect(root,size,run,child,scan,first,second,base(env,hit,row),r,i,row))))))))

def query(get: Call(),root: Call(),size: Call(),run: Call(),child: Call(),scan: Scan(),first: Call(),second: Call(),save: Save(),
          +env: G.Env,+r: S.Value,+i: S.Value) -> S.Value:
  staged(False{},True{},get,root,size,run,child,scan,first,second,save,env,r,i)
