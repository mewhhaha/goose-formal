import Base
import ./Bits.bend as B
import ./Fields.bend as Y
import ./Immediate.bend as I
import ./LebMachine.bend as H
import ./LebWrite.bend as L
import ./Parts.bend as P
import ./Refine.bend as R
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Wasm.bend as W

# Each shortcut assembles a fixed array in Wasm scratch memory.
# Identify the variable part with the shortest prefixed encoding.
def single(+xs: List<&2,Nat>, +head: List<&2,Nat>, +x: Nat,
           stop: {B.high(7n,x) == 0n : Nat} & {B.high(7n,x) == 0n : Nat}) ->
  {P.buffer(xs,S.concat(head,[H.low(x)])) == P.buffer(xs,S.concat(head,P.unsigned(x))) : S.Value}:
  (p,q) = stop
  +start = P.buffer(xs,S.concat(head,[H.low(x)]))
  %Equal.sym(List<&2,Nat>,P.unsigned(x),[B.low(7n,x)],I.short(x,p)) :
    {start == P.buffer(xs,S.concat(head,_)) : S.Value}
  %H.last(x,q) : {start == P.buffer(xs,S.concat(head,[_])) : S.Value}
  {==}

def pair(+xs: List<&2,Nat>, +tag: Nat, +x: Nat, +k: Nat, more: {B.high(7n,x) == 1n+k : Nat},
         stop: {B.high(14n,x) == 0n : Nat} & {B.high(14n,x) == 0n : Nat}) ->
  {P.buffer(xs,[tag,H.leading(x),H.low(S.signed_shift(x,7n))]) ==
   P.buffer(xs,tag <> P.unsigned(x)) : S.Value}:
  (p,q) = stop
  +start = P.buffer(xs,[tag,H.leading(x),H.low(S.signed_shift(x,7n))])
  +lo : Nat = 128n+B.low(7n,x)
  +hi = B.low(7n,B.high(7n,x))
  %Equal.sym(List<&2,Nat>,P.unsigned(x),[lo,hi],I.medium(x,k,more,p)) :
    {start == P.buffer(xs,tag <> _) : S.Value}
  %H.start_byte(x) : {start == P.buffer(xs,[tag,_,hi]) : S.Value}
  %H.end_byte(x,R.duplicate(Nat,B.high(14n,x),0n,q)) :
    {start == P.buffer(xs,[tag,H.leading(x),_]) : S.Value}
  {==}

def opcode(+xs: List<&2,Nat>, +tag: Nat, +x: Nat, +slow: S.Value,
           last: {slow == P.buffer(xs,tag <> P.unsigned(x)) : S.Value}) ->
  {H.select(x,P.buffer(xs,[tag,H.low(x)]),P.buffer(xs,[tag,H.leading(x),H.low(S.signed_shift(x,7n))]),slow) ==
   P.buffer(xs,tag <> P.unsigned(x)) : S.Value}:
  +a = P.buffer(xs,[tag,H.low(x)])
  +b = P.buffer(xs,[tag,H.leading(x),H.low(S.signed_shift(x,7n))])
  +goal = P.buffer(xs,tag <> P.unsigned(x))
  %Equal.sym(S.Value,H.select(x,a,b,slow),L.paths(x,a,b,slow),H.invert(x,a,b,slow)) :
    {_ == goal : S.Value}
  I.dispatch(x,a,b,slow,goal,
    p => single(xs,[tag],x,R.duplicate(Nat,B.high(7n,x),0n,p)),
    +k => p => q => pair(xs,tag,x,k,p,R.duplicate(Nat,B.high(14n,x),0n,q)),last)

def reverse(+b: Bool, +fast: S.Value, +slow: S.Value) ->
  {S.choose(S.bit(b),slow,fast) == S.choose(S.bit(Bool.not(b)),fast,slow) : S.Value}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def memory(+xs: List<&2,Nat>, +tag: Nat, +a: Nat, +x: Nat, +slow: S.Value,
           last: {slow == P.buffer(xs,tag <> H.digit(a) <> P.unsigned(x)) : S.Value}) ->
  {S.choose(S.bit(Nat.is_ge(x,128n)),slow,P.buffer(xs,[tag,H.digit(a),H.low(x)])) ==
   P.buffer(xs,tag <> B.low(7n,a) <> P.unsigned(x)) : S.Value}:
  +align = H.digit(a)
  +fast = P.buffer(xs,[tag,align,H.low(x)])
  +start = S.choose(S.bit(Nat.is_ge(x,128n)),slow,fast)
  +goal = P.buffer(xs,tag <> align <> P.unsigned(x))
  %H.plain(a) : {start == P.buffer(xs,tag <> _ <> P.unsigned(x)) : S.Value}
  Equal.trans(S.Value,start,S.choose(S.bit(Nat.is_lt(x,128n)),fast,slow),goal,
    %Z.reverse(Nat.cmp(x,128n)) : {start == S.choose(S.bit(_),fast,slow) : S.Value}
    reverse(Nat.is_ge(x,128n),fast,slow),
    I.split(x,fast,slow,goal,
      p => single(xs,[tag,align],x,R.duplicate(Nat,B.high(7n,x),0n,p)),last))

def slow(+fs: List<&2,Y.Field>, +writer: Y.Writer, +ptr: Nat, +xs: List<&2,Nat>, +m: Nat,
         calls: Y.Calls(fs,writer,ptr,m)) ->
  {Y.run(fs,writer,ptr,xs,Nil{},0n,0n,Y.capacity(fs),m,10n) ==
   P.buffer(xs,Y.suffix(fs)) : S.Value}:
  Y.correct(fs,writer,ptr,xs,Nil{},Y.capacity(fs),m,Y.enough(fs),calls)

def link(+code: W.Code, +ls: W.Locals, +m: Nat, +branch: S.Value, +source: S.Value, +goal: S.Value,
         program: {W.run_with(code,ls,m,10n) == branch : S.Value},
         machine: {branch == goal : S.Value}, returns: {source == goal : S.Value}) ->
  {W.run(code,ls,m) == source : S.Value}:
  Equal.trans(S.Value,W.run_with(code,ls,m,10n),branch,source,program,
    Equal.trans(S.Value,branch,goal,source,machine,Equal.sym(S.Value,source,goal,returns)))
