import Base
import ./Bits.bend as B
import ./Leb.bend as D
import ./LebWrite.bend as P
import ./Mask.bend as M
import ./Semantics.bend as S

# A format is a sequence of fields. Procedure and Return preserve the
# evaluation order at an actual call boundary and at a void return.
type Format is Data:
  Byte{x: Nat}
  Unsigned{x: Nat}
  Raw{data: List<&2,Nat>}
  Procedure{body: Format}
  Then{first: Format, rest: Format}
  Return{last: Format}

def unsigned(x: Nat) -> List<&2,Nat>:
  D.encode(10n,B.low(64n,x))

def bytes(t: Format) -> List<&2,Nat>:
  match t:
    case Byte{x}:
      [B.low(8n,x)]
    case Unsigned{x}:
      unsigned(x)
    case Raw{data}:
      data
    case Procedure{body}:
      bytes(body)
    case Then{first,rest}:
      S.concat(bytes(first),bytes(rest))
    case Return{last}:
      bytes(last)

def push(+out: S.Value, b: S.Value) -> S.Value:
  S.seq(out,S.bind(S.apply(~S.push,out,b),+v => v))

def cast(x: Nat) -> S.Value:
  S.checked_narrow(S.Word{8n},S.Word{B.masked(64n,x,255n)})

def run(t: Format, +out: S.Value) -> S.Value:
  match t:
    case Byte{x}:
      push(out,cast(x))
    case Unsigned{x}:
      P.number(out,x)
    case Raw{data}:
      S.seq(out,S.bind(S.apply(~S.splice,out,S.view(data)),+v => v))
    case Procedure{body}:
      S.seq(out,run(body,out))
    case Then{first,rest}:
      S.chain(run(first,out),+v => run(rest,v))
    case Return{last}:
      S.chain(run(last,out),+v => v)

def buffer(xs: List<&2,Nat>, ys: List<&2,Nat>) -> S.Value:
  S.Good{S.Buffer{xs,ys}}

def assoc(xs: List<&2,Nat>, +ys: List<&2,Nat>, +zs: List<&2,Nat>) ->
  {S.concat(S.concat(xs,ys),zs) == S.concat(xs,S.concat(ys,zs)) : List<&2,Nat>}:
  match xs:
    case Nil{}:
      {==}
    case +x <> +tail:
      %assoc(tail,ys,zs) : {x <> S.concat(S.concat(tail,ys),zs) == x <> _ : List<&2,Nat>}
      {==}

def count(xs: List<&2,Nat>, +ys: List<&2,Nat>) ->
  {S.count(S.concat(xs,ys)) == Nat.add(S.count(xs),S.count(ys)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case x <> +tail:
      %count(tail,ys) : {1n+S.count(S.concat(tail,ys)) == 1n+_ : Nat}
      {==}

def valid(+n: Nat) -> {True{} == Nat.is_eq(n,n) : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+i:
      valid(i)

def finish(+v: S.Value) -> S.Value:
  S.seq(v,v)

def raw(+xs: List<&2,Nat>, +ys: List<&2,Nat>, +data: List<&2,Nat>) ->
  {run(Raw{data},buffer(xs,ys)) == buffer(xs,S.concat(ys,data)) : S.Value}:
  +out = buffer(xs,S.concat(ys,data))
  %valid(S.count(data)) : {finish(S.within(_,out)) == out : S.Value}
  {==}

def byte(+xs: List<&2,Nat>, +ys: List<&2,Nat>, +x: Nat) ->
  {run(Byte{x},buffer(xs,ys)) == buffer(xs,S.concat(ys,[B.low(8n,x)])) : S.Value}:
  %P.last(ys,B.low(8n,x)) : {push(buffer(xs,ys),cast(x)) == buffer(xs,_) : S.Value}
  %Equal.sym(S.Value,cast(x),S.word(B.low(8n,x)),M.masked_cast(8n,56n,x)) :
    {push(buffer(xs,ys),_) == buffer(xs,S.append(ys,B.low(8n,x))) : S.Value}
  {==}

def follow(t: Format, v: S.Value) -> S.Value:
  S.chain(v,+x => run(t,x))

law correct:
  for t: Format
  for +xs: List<&2,Nat>
  for +ys: List<&2,Nat>
  {run(t,buffer(xs,ys)) == buffer(xs,S.concat(ys,bytes(t))) : S.Value}

def correct(t,xs,ys):
  match t:
    case Byte{x}:
      byte(xs,ys,x)
    case Unsigned{x}:
      P.integer(xs,ys,x)
    case Raw{data}:
      raw(xs,ys,data)
    case Procedure{body}:
      correct(body,xs,ys)
    case Then{+a,+b}:
      +mid = S.concat(ys,bytes(a))
      +v = buffer(xs,mid)
      %assoc(ys,bytes(a),bytes(b)) :
        {follow(b,run(a,buffer(xs,ys))) == buffer(xs,_) : S.Value}
      %Equal.sym(S.Value,run(a,buffer(xs,ys)),v,correct(a,xs,ys)) :
        {follow(b,_) == buffer(xs,S.concat(mid,bytes(b))) : S.Value}
      correct(b,xs,mid)
    case Return{+last}:
      +v = buffer(xs,S.concat(ys,bytes(last)))
      %Equal.sym(S.Value,run(last,buffer(xs,ys)),v,correct(last,xs,ys)) :
        {S.chain(_,+x => x) == v : S.Value}
      {==}

def name(+data: List<&2,Nat>) -> Format:
  Then{Unsigned{S.count(data)},Return{Raw{data}}}
