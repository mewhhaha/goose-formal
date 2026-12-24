import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SpongeRound.bend as N
import ./SpongeRun.bend as R
import ./SpongeSeat.bend as E
import ./SpongeText.bend as T
import ./SpongeTrip.bend as K
import ./Wasm.bend as W

# What the bytes after the blocks add to the result.
def value(+t: Nat, +p: S.Policy, +xs: List<&2,Nat>, x: K.Done) -> S.Value:
  match x:
    case K.Out{+s,+at,ls}: R.finish(t,p,xs,s,at)
    case K.Stuck{}: S.Fault{}

def open(h: Bool, x: S.Value) -> S.Value: S.choose(S.bit(h),x,S.Fault{})

def turned(+t: Nat, c: Cmp, h0: Bool, h1: Bool, h2: Bool, h3: Bool, h4: Bool, h5: Bool, h6: Bool, h7: Bool, +p: S.Policy, +xs: List<&2,Nat>, +s: T.Sponge, +at: Nat, +ls: W.Locals, +done: K.Done) ->
  {value(t,p,xs,Bool.pick(K.Done,Cmp.is_gt(c),K.Out{s,at,ls},K.kept(h0,K.kept(h1,K.kept(h2,K.kept(h3,K.kept(h4,K.kept(h5,K.kept(h6,K.kept(h7,done)))))))))) ==
    S.choose(S.bit(Cmp.is_le(c)),open(h0,open(h1,open(h2,open(h3,open(h4,open(h5,open(h6,open(h7,value(t,p,xs,done))))))))),R.finish(t,p,xs,s,at)) : S.Value}:
  match c h0 h1 h2 h3 h4 h5 h6 h7:
    case GT{} _ _ _ _ _ _ _ _: {==}
    case LT{} False{} _ _ _ _ _ _ _: {==}
    case LT{} True{} False{} _ _ _ _ _ _: {==}
    case LT{} True{} True{} False{} _ _ _ _ _: {==}
    case LT{} True{} True{} True{} False{} _ _ _ _: {==}
    case LT{} True{} True{} True{} True{} False{} _ _ _: {==}
    case LT{} True{} True{} True{} True{} True{} False{} _ _: {==}
    case LT{} True{} True{} True{} True{} True{} True{} False{} _: {==}
    case LT{} True{} True{} True{} True{} True{} True{} True{} False{}: {==}
    case LT{} True{} True{} True{} True{} True{} True{} True{} True{}: {==}
    case EQ{} False{} _ _ _ _ _ _ _: {==}
    case EQ{} True{} False{} _ _ _ _ _ _: {==}
    case EQ{} True{} True{} False{} _ _ _ _ _: {==}
    case EQ{} True{} True{} True{} False{} _ _ _ _: {==}
    case EQ{} True{} True{} True{} True{} False{} _ _ _: {==}
    case EQ{} True{} True{} True{} True{} True{} False{} _ _: {==}
    case EQ{} True{} True{} True{} True{} True{} True{} False{} _: {==}
    case EQ{} True{} True{} True{} True{} True{} True{} True{} False{}: {==}
    case EQ{} True{} True{} True{} True{} True{} True{} True{} True{}: {==}

def near(+i: Nat, +at: Nat, +j: Nat, few: Z.Below(j,8n), eq: {E.seat(61n,i) == at : Nat}) -> {S.sum(64n,at,j) == Nat.add(at,j) : Nat}:
  %eq : {S.sum(64n,_,j) == Nat.add(_,j) : Nat}
  E.inside(61n,i,j,few)

def later(+i: Nat, +at: Nat, eq: {E.seat(61n,i) == at : Nat}) -> {E.seat(61n,1n+i) == S.sum(64n,at,8n) : Nat}:
  %eq : {E.seat(61n,1n+i) == S.sum(64n,_,8n) : Nat}
  Equal.sym(Nat,S.sum(64n,E.seat(61n,i),8n),E.seat(61n,1n+i),E.next(61n,i))

# The eight positions as sums that wrap and as plain sums.
def body(+t: Nat, +n: Nat, +m: Nat, +xs: List<&2,Nat>, +lim: Nat, +s: T.Sponge, +at: Nat, +q1: Nat, +q2: Nat, +q3: Nat, +q4: Nat, +q5: Nat, +q6: Nat, +q7: Nat, +to: Nat) -> S.Value:
  open(R.held(xs,at),open(R.held(xs,q1),open(R.held(xs,q2),open(R.held(xs,q3),open(R.held(xs,q4),open(R.held(xs,q5),open(R.held(xs,q6),open(R.held(xs,q7),R.blocks(n,t,S.Modulo{m},xs,lim,T.feed(s,R.place(56n,R.place(48n,R.place(40n,R.place(32n,R.place(24n,R.place(16n,R.place(8n,W.byte(xs,at),W.byte(xs,q1)),W.byte(xs,q2)),W.byte(xs,q3)),W.byte(xs,q4)),W.byte(xs,q5)),W.byte(xs,q6)),W.byte(xs,q7))),to)))))))))

def same(+t: Nat, +n: Nat, +m: Nat, +xs: List<&2,Nat>, +lim: Nat, +s: T.Sponge, +i: Nat, +at: Nat, +to: Nat, +eq: {E.seat(61n,i) == at : Nat}) ->
  {body(t,n,m,xs,lim,s,at,S.sum(64n,at,1n),S.sum(64n,at,2n),S.sum(64n,at,3n),S.sum(64n,at,4n),S.sum(64n,at,5n),S.sum(64n,at,6n),S.sum(64n,at,7n),to) == body(t,n,m,xs,lim,s,at,Nat.add(at,1n),Nat.add(at,2n),Nat.add(at,3n),Nat.add(at,4n),Nat.add(at,5n),Nat.add(at,6n),Nat.add(at,7n),to) : S.Value}:
  %Equal.sym(Nat,S.sum(64n,at,1n),Nat.add(at,1n),near(i,at,1n,Unit{},eq)) :
    {body(t,n,m,xs,lim,s,at,_,S.sum(64n,at,2n),S.sum(64n,at,3n),S.sum(64n,at,4n),S.sum(64n,at,5n),S.sum(64n,at,6n),S.sum(64n,at,7n),to) == body(t,n,m,xs,lim,s,at,Nat.add(at,1n),Nat.add(at,2n),Nat.add(at,3n),Nat.add(at,4n),Nat.add(at,5n),Nat.add(at,6n),Nat.add(at,7n),to) : S.Value}
  %Equal.sym(Nat,S.sum(64n,at,2n),Nat.add(at,2n),near(i,at,2n,Unit{},eq)) :
    {body(t,n,m,xs,lim,s,at,Nat.add(at,1n),_,S.sum(64n,at,3n),S.sum(64n,at,4n),S.sum(64n,at,5n),S.sum(64n,at,6n),S.sum(64n,at,7n),to) == body(t,n,m,xs,lim,s,at,Nat.add(at,1n),Nat.add(at,2n),Nat.add(at,3n),Nat.add(at,4n),Nat.add(at,5n),Nat.add(at,6n),Nat.add(at,7n),to) : S.Value}
  %Equal.sym(Nat,S.sum(64n,at,3n),Nat.add(at,3n),near(i,at,3n,Unit{},eq)) :
    {body(t,n,m,xs,lim,s,at,Nat.add(at,1n),Nat.add(at,2n),_,S.sum(64n,at,4n),S.sum(64n,at,5n),S.sum(64n,at,6n),S.sum(64n,at,7n),to) == body(t,n,m,xs,lim,s,at,Nat.add(at,1n),Nat.add(at,2n),Nat.add(at,3n),Nat.add(at,4n),Nat.add(at,5n),Nat.add(at,6n),Nat.add(at,7n),to) : S.Value}
  %Equal.sym(Nat,S.sum(64n,at,4n),Nat.add(at,4n),near(i,at,4n,Unit{},eq)) :
    {body(t,n,m,xs,lim,s,at,Nat.add(at,1n),Nat.add(at,2n),Nat.add(at,3n),_,S.sum(64n,at,5n),S.sum(64n,at,6n),S.sum(64n,at,7n),to) == body(t,n,m,xs,lim,s,at,Nat.add(at,1n),Nat.add(at,2n),Nat.add(at,3n),Nat.add(at,4n),Nat.add(at,5n),Nat.add(at,6n),Nat.add(at,7n),to) : S.Value}
  %Equal.sym(Nat,S.sum(64n,at,5n),Nat.add(at,5n),near(i,at,5n,Unit{},eq)) :
    {body(t,n,m,xs,lim,s,at,Nat.add(at,1n),Nat.add(at,2n),Nat.add(at,3n),Nat.add(at,4n),_,S.sum(64n,at,6n),S.sum(64n,at,7n),to) == body(t,n,m,xs,lim,s,at,Nat.add(at,1n),Nat.add(at,2n),Nat.add(at,3n),Nat.add(at,4n),Nat.add(at,5n),Nat.add(at,6n),Nat.add(at,7n),to) : S.Value}
  %Equal.sym(Nat,S.sum(64n,at,6n),Nat.add(at,6n),near(i,at,6n,Unit{},eq)) :
    {body(t,n,m,xs,lim,s,at,Nat.add(at,1n),Nat.add(at,2n),Nat.add(at,3n),Nat.add(at,4n),Nat.add(at,5n),_,S.sum(64n,at,7n),to) == body(t,n,m,xs,lim,s,at,Nat.add(at,1n),Nat.add(at,2n),Nat.add(at,3n),Nat.add(at,4n),Nat.add(at,5n),Nat.add(at,6n),Nat.add(at,7n),to) : S.Value}
  %Equal.sym(Nat,S.sum(64n,at,7n),Nat.add(at,7n),near(i,at,7n,Unit{},eq)) :
    {body(t,n,m,xs,lim,s,at,Nat.add(at,1n),Nat.add(at,2n),Nat.add(at,3n),Nat.add(at,4n),Nat.add(at,5n),Nat.add(at,6n),_,to) == body(t,n,m,xs,lim,s,at,Nat.add(at,1n),Nat.add(at,2n),Nat.add(at,3n),Nat.add(at,4n),Nat.add(at,5n),Nat.add(at,6n),Nat.add(at,7n),to) : S.Value}
  {==}

def stepped(+t: Nat, +n: Nat, +m: Nat, +xs: List<&2,Nat>, +lim: Nat, +s: T.Sponge, +at: Nat) ->
  {R.blocks(1n+n,t,S.Modulo{m},xs,lim,s,at) ==
    S.choose(S.bit(Cmp.is_le(Z.compare(at,lim))),body(t,n,m,xs,lim,s,at,Nat.add(at,1n),Nat.add(at,2n),Nat.add(at,3n),Nat.add(at,4n),Nat.add(at,5n),Nat.add(at,6n),Nat.add(at,7n),S.sum(64n,at,8n)),R.finish(t,S.Modulo{m},xs,s,at)) : S.Value}:
  {==}

def spelled(+t: Nat, +n: Nat, +m: Nat, +xs: List<&2,Nat>, +lim: Nat, +s: T.Sponge, +at: Nat, +to: Nat, +done: K.Done,
            eq: {value(t,S.Modulo{m},xs,done) == R.blocks(n,t,S.Modulo{m},xs,lim,T.feed(s,K.text(xs,at)),to) : S.Value}) ->
  {open(R.held(xs,at),open(R.held(xs,S.sum(64n,at,1n)),open(R.held(xs,S.sum(64n,at,2n)),open(R.held(xs,S.sum(64n,at,3n)),open(R.held(xs,S.sum(64n,at,4n)),open(R.held(xs,S.sum(64n,at,5n)),open(R.held(xs,S.sum(64n,at,6n)),open(R.held(xs,S.sum(64n,at,7n)),value(t,S.Modulo{m},xs,done))))))))) ==
    body(t,n,m,xs,lim,s,at,S.sum(64n,at,1n),S.sum(64n,at,2n),S.sum(64n,at,3n),S.sum(64n,at,4n),S.sum(64n,at,5n),S.sum(64n,at,6n),S.sum(64n,at,7n),to) : S.Value}:
  %Equal.sym(S.Value,value(t,S.Modulo{m},xs,done),R.blocks(n,t,S.Modulo{m},xs,lim,T.feed(s,K.text(xs,at)),to),eq) :
    {open(R.held(xs,at),open(R.held(xs,S.sum(64n,at,1n)),open(R.held(xs,S.sum(64n,at,2n)),open(R.held(xs,S.sum(64n,at,3n)),open(R.held(xs,S.sum(64n,at,4n)),open(R.held(xs,S.sum(64n,at,5n)),open(R.held(xs,S.sum(64n,at,6n)),open(R.held(xs,S.sum(64n,at,7n)),_)))))))) == body(t,n,m,xs,lim,s,at,S.sum(64n,at,1n),S.sum(64n,at,2n),S.sum(64n,at,3n),S.sum(64n,at,4n),S.sum(64n,at,5n),S.sum(64n,at,6n),S.sum(64n,at,7n),to) : S.Value}
  {==}

# The loop on the machine computes the numbers of the block law.
def follow(k: Nat, +t: Nat, +i: Nat, +r: Nat, +h: W.Slot, +xs: List<&2,Nat>, +ptr: Nat, +lim: Nat, +s: T.Sponge, +at: Nat, +ls: W.Locals, +m: Nat, +eq: {E.seat(61n,i) == at : Nat}) ->
  {value(t,S.Modulo{m},xs,K.trips(k,r,h,xs,ptr,lim,s,at,ls)) == R.blocks(k,t,S.Modulo{m},xs,lim,s,at) : S.Value}:
  match k s:
    case 0n _: {==}
    case 1n+ +n T.Lanes{+a,+b,+c,+d,+w}:
      +p : S.Policy = S.Modulo{m}
      +s : T.Sponge = T.Lanes{a,b,c,d,w}
      +to = S.sum(64n,at,8n)
      +fed = T.feed(s,K.text(xs,at))
      +next = N.end0(r,h,xs,ptr,lim,a,b,c,d,w,at,ls,K.text(xs,at))
      +done : K.Done = K.trips(n,r,h,xs,ptr,lim,fed,to,next)
      +fin = R.finish(t,p,xs,s,at)
      +low = Cmp.is_le(Z.compare(at,lim))
      +plain = body(t,n,m,xs,lim,s,at,Nat.add(at,1n),Nat.add(at,2n),Nat.add(at,3n),Nat.add(at,4n),Nat.add(at,5n),Nat.add(at,6n),Nat.add(at,7n),to)
      %Equal.sym(S.Value,R.blocks(1n+n,t,p,xs,lim,s,at),S.choose(S.bit(low),plain,fin),stepped(t,n,m,xs,lim,s,at)) :
        {value(t,p,xs,K.trips(1n+n,r,h,xs,ptr,lim,s,at,ls)) == _ : S.Value}
      %same(t,n,m,xs,lim,s,i,at,to,eq) : {value(t,p,xs,K.trips(1n+n,r,h,xs,ptr,lim,s,at,ls)) == S.choose(S.bit(low),_,fin) : S.Value}
      %spelled(t,n,m,xs,lim,s,at,to,done,follow(n,t,1n+i,r,h,xs,ptr,lim,fed,to,next,m,later(i,at,eq))) :
        {value(t,p,xs,K.trips(1n+n,r,h,xs,ptr,lim,s,at,ls)) == S.choose(S.bit(low),_,fin) : S.Value}
      turned(t,Z.compare(at,lim),R.held(xs,at),R.held(xs,S.sum(64n,at,1n)),R.held(xs,S.sum(64n,at,2n)),R.held(xs,S.sum(64n,at,3n)),R.held(xs,S.sum(64n,at,4n)),R.held(xs,S.sum(64n,at,5n)),R.held(xs,S.sum(64n,at,6n)),R.held(xs,S.sum(64n,at,7n)),p,xs,s,at,ls,done)
