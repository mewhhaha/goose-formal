import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./TypeQuery.bend as K

# cc_array_kind maps TY_SLICE to A_SLICE. The other cases retain
# the stored array kind, including when cc_kind returned TY_UNKNOWN.
def first(negative: Bool,past: Bool,kind: Nat,stored: Nat) -> Nat:
  slice = Bool.and(Bool.not(negative),Bool.and(Bool.not(past),Nat.is_eq(kind,6n)))
  Bool.pick(Nat,slice,5n,stored)

# cc_prefix inspects the stored array kind even when the first number
# was overridden. Limited arrays with negative counts have no prefix.
def width(variable: Bool,other: Bool,negative: Bool,+positive: Bool,+n: Nat) -> Nat:
  Bool.pick(Nat,Bool.and(variable,positive),n,
    Bool.pick(Nat,Bool.or(other,negative),0n,Bool.pick(Nat,positive,n,1n)))

def prefix(+stored: Nat,count: Nat,+n: Nat) -> Nat:
  width(Nat.is_eq(stored,1n),Nat.is_ne(stored,2n),Cmp.is_lt(Z.compare(count,0n)),Cmp.is_gt(Z.compare(n,0n)),n)

def output(kind: Nat,count: Nat,size: Nat) -> List<&2,Nat>:
  left = S.concat(S.signed_digits(kind),[44n])
  middle = S.concat(S.concat(left,S.signed_digits(count)),[44n])
  S.concat(middle,S.signed_digits(size))

def fields(negative: Bool,past: Bool,+row: List<&2,Nat>) -> List<&2,Nat>:
  +stored = S.cell(row,9n)
  +count = S.cell(row,2n)
  output(first(negative,past,S.cell(row,0n),stored),count,prefix(stored,count,S.cell(row,11n)))

def suffix(+xs: List<&2,List<&2,Nat>>,+id: Nat) -> List<&2,Nat>:
  fields(Cmp.is_lt(Z.compare(id,0n)),Cmp.is_ge(Z.compare(id,S.rows(xs))),S.row_at(xs,id))

# The initial p.types[id] read is unconditional. This entry point
# receives the ID unchanged, including in the helper calls.
def text(+xs: List<&2,List<&2,Nat>>,pre: List<&2,Nat>,+id: Nat) -> S.Value:
  S.within(Nat.is_lt(id,S.rows(xs)),S.Good{S.Buffer{pre,suffix(xs,id)}})

def read_kind(negative: Bool,past: Bool,+inside: Bool,kind: Nat,stored: Nat) -> S.Value:
  S.choose(S.binary(S.Eq{},S.Exact{},K.lookup(negative,past,inside,kind),S.word(6n)),
    S.word(5n),S.within(inside,S.word(stored)))

def read_prefix(+row: S.Value) -> S.Value:
  +stored = S.member(row,9n)
  +size = S.member(row,11n)
  +positive = S.binary(S.SignedGt{},S.Exact{},size,S.word(0n))
  S.seq(row,S.choose(S.binary(S.And{},S.Exact{},S.binary(S.Eq{},S.Exact{},stored,S.word(1n)),positive),size,
    S.choose(S.binary(S.Or{},S.Exact{},S.binary(S.Ne{},S.Exact{},stored,S.word(2n)),
      S.binary(S.SignedLt{},S.Exact{},S.member(row,2n),S.word(0n))),S.word(0n),
      S.choose(positive,size,S.word(1n)))))

def number(out: S.Value,value: S.Value) -> S.Value:
  S.bind(value,+n => S.apply(~S.splice,out,S.signed_text(n)))

def comma(out: S.Value) -> S.Value:
  S.apply(~S.splice,out,S.view([44n]))

def format(pre: List<&2,Nat>,kind: S.Value,count: S.Value,size: S.Value) -> S.Value:
  text = S.bind(number(S.buffer(pre),kind),+a => S.bind(comma(a),+b =>
    S.bind(number(b,count),+c => S.bind(comma(c),+d => number(d,size)))))
  S.bind(text,+result => result)

def raw(negative: Bool,past: Bool,+inside: Bool,+row: List<&2,Nat>,pre: List<&2,Nat>) -> S.Value:
  +v = S.within(inside,S.Good{S.Row{row}})
  kind = read_kind(negative,past,inside,S.cell(row,0n),S.cell(row,9n))
  S.bind(v,+copy => format(pre,kind,S.member(copy,2n),read_prefix(v)))

def choose(+test: Bool,+yes: Nat,+no: Nat) ->
  {S.choose(S.bit(test),S.word(yes),S.word(no)) == S.word(Bool.pick(Nat,test,yes,no)) : S.Value}:
  match test:
    case True{}: {==}
    case False{}: {==}

def kind(+negative: Bool,+past: Bool,+k: Nat,+stored: Nat) ->
  {read_kind(negative,past,True{},k,stored) == S.word(first(negative,past,k,stored)) : S.Value}:
  match negative past:
    case True{} _: {==}
    case False{} True{}: {==}
    case False{} False{}: choose(Nat.is_eq(k,6n),5n,stored)

def limited(+other: Bool,+negative: Bool,+positive: Bool,+n: Nat) ->
  {S.choose(S.choose(S.bit(other),S.bit(True{}),S.bit(negative)),S.word(0n),
    S.choose(S.bit(positive),S.word(n),S.word(1n))) ==
    S.word(Bool.pick(Nat,Bool.or(other,negative),0n,Bool.pick(Nat,positive,n,1n))) : S.Value}:
  match other negative:
    case True{} _: {==}
    case False{} True{}: {==}
    case False{} False{}: choose(positive,n,1n)

def size(+variable: Bool,+other: Bool,+negative: Bool,+positive: Bool,+n: Nat) ->
  {S.choose(S.choose(S.bit(variable),S.bit(positive),S.bit(False{})),S.word(n),
    S.choose(S.choose(S.bit(other),S.bit(True{}),S.bit(negative)),S.word(0n),
      S.choose(S.bit(positive),S.word(n),S.word(1n)))) ==
    S.word(width(variable,other,negative,positive,n)) : S.Value}:
  match variable positive:
    case True{} True{}: {==}
    case True{} False{}: limited(other,negative,False{},n)
    case False{} _: limited(other,negative,positive,n)

def loaded(+negative: Bool,+past: Bool,+inside: Bool,+row: List<&2,Nat>,+pre: List<&2,Nat>) ->
  {raw(negative,past,inside,row,pre) ==
    S.within(inside,S.Good{S.Buffer{pre,fields(negative,past,row)}}) : S.Value}:
  match inside:
    case False{}: {==}
    case True{}:
      +k = S.cell(row,0n)
      +count = S.cell(row,2n)
      +stored = S.cell(row,9n)
      +n = S.cell(row,11n)
      +a = first(negative,past,k,stored)
      +b = prefix(stored,count,n)
      +expected : S.Value = S.Good{S.Buffer{pre,output(a,count,b)}}
      +value = read_prefix(S.Good{S.Row{row}})
      %Equal.sym(S.Value,read_kind(negative,past,True{},k,stored),S.word(a),kind(negative,past,k,stored)) :
        {format(pre,_,S.word(count),value) == expected : S.Value}
      %Equal.sym(S.Value,value,S.word(b),
        size(Nat.is_eq(stored,1n),Nat.is_ne(stored,2n),Cmp.is_lt(Z.compare(count,0n)),Cmp.is_gt(Z.compare(n,0n)),n)) :
        {format(pre,S.word(a),S.word(count),_) == expected : S.Value}
      {==}

def source(+xs: List<&2,List<&2,Nat>>,+pre: List<&2,Nat>,+id: Nat,m: Nat) ->
  {G.eval(C.tree(),C.inputs(xs,pre,id),S.Modulo{m}) == text(xs,pre,id) : S.Value}:
  loaded(Cmp.is_lt(Z.compare(id,0n)),Cmp.is_ge(Z.compare(id,S.rows(xs))),
    Nat.is_lt(id,S.rows(xs)),S.row_at(xs,id),pre)
