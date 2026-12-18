import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bits.bend as B
import ./Token.bend as T
import ./Goose.bend as G
import ./Model.bend as M
import ./Capture.bend as C
import ./KeyTranslation.bend as Tr
import ./Window.bend as Win

# The optimized missing-token result is the low 31 bits of the FNV
# seed. Keep it as a 64-bit pattern, just like the quoted constant.
def missing() -> S.Value:
  S.magnitude([69n,59n,114n,8n])

def masked(value: S.Value) -> S.Value:
  S.binary(S.BitAnd{64n},S.Exact{},value,S.boundary(False{},31n))

def seed() -> {masked(S.magnitude([69n,59n,114n,8n,8n])) == missing() : S.Value}:
  {==}

def region(+data: List<&2,Nat>, +row: List<&2,Nat>) -> Win.Range:
  Win.Part{T.start(row),Nat.sub(T.stop(row),T.start(row)),data}

def view(+data: List<&2,Nat>, +row: List<&2,Nat>) -> S.Value:
  S.within(Nat.is_le(T.stop(row),S.count(data)),
    S.within(Nat.is_le(T.start(row),T.stop(row)),Win.view(region(data,row))))

def choose(+p: S.Policy, +row: List<&2,Nat>, hash: S.Value) -> S.Value:
  +x = S.cell(row,3n)
  +test = S.choose(S.bit(Nat.is_eq(S.cell(row,7n),1n)),S.bit(Cmp.is_gt(Z.compare32(x,0n))),S.bit(False{}))
  S.choose(test,S.calculate(S.Minus{},False{},p,S.word(0n),S.word(B.extend(31n,32n,x))),masked(hash))

def token(p: S.Policy, +data: List<&2,Nat>, +row: List<&2,Nat>, inside: Bool) -> S.Value:
  S.within(inside,choose(p,row,M.callee0(view(data,row))))

def query(p: S.Policy, +data: List<&2,Nat>, +row: List<&2,Nat>, neg: Bool, past: Bool, inside: Bool) -> S.Value:
  S.choose(T.logic(neg,past),missing(),token(p,data,row,inside))

def run(p: S.Policy, +data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat) -> S.Value:
  +i = S.bits64(id)
  +n = S.rows(rows)
  query(p,data,S.row_at(rows,i),Cmp.is_lt(Z.compare(i,0n)),Cmp.is_ge(Z.compare(i,n)),Nat.is_lt(i,n))

def body(+p: S.Policy, +data: List<&2,Nat>, +row: List<&2,Nat>, +inside: Bool, +env: G.Env) -> S.Value:
  +v = S.within(inside,S.Good{S.Row{row}})
  +r = S.apply(~S.subview,S.view(data),S.apply(~S.pair,S.widen32(S.member(v,1n)),S.widen32(S.member(v,2n))))
  +arg = Tr.call(r,G.Bind{2n,v,env},p)
  +x = S.member(v,3n)
  +test = S.binary(S.And{},p,S.binary(S.Eq{},p,S.member(v,7n),S.word(1n)),
    S.binary(S.SignedGt32{},p,x,S.word(0n)))
  S.seq(v,S.choose(test,S.calculate(S.Minus{},False{},p,S.word(0n),S.widen32(x)),
    S.binary(S.BitAnd{64n},p,arg,S.boundary(False{},31n))))

def translate(+p: S.Policy, +data: List<&2,Nat>, +row: List<&2,Nat>, +inside: Bool, +env: G.Env) ->
  {body(p,data,row,inside,env) == token(p,data,row,inside) : S.Value}:
  match p inside:
    case _ False{}: {==}
    case S.Exact{} True{}:
      +frame : G.Env = G.Bind{2n,S.Good{S.Row{row}},env}
      %Tr.range(region(data,row),Nat.is_le(T.start(row),T.stop(row)),
                Nat.is_le(T.stop(row),S.count(data)),frame,S.Exact{}) :
        {body(S.Exact{},data,row,True{},env) == choose(S.Exact{},row,_) : S.Value} {==}
    case S.Modulo{+m} True{}:
      +frame : G.Env = G.Bind{2n,S.Good{S.Row{row}},env}
      %Tr.range(region(data,row),Nat.is_le(T.start(row),T.stop(row)),
                Nat.is_le(T.stop(row),S.count(data)),frame,S.Modulo{m}) :
        {body(S.Modulo{m},data,row,True{},env) == choose(S.Modulo{m},row,_) : S.Value} {==}

def project(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat, +p: S.Policy) ->
  {G.eval(C.tree(),C.inputs(data,rows,id),p) == run(p,data,rows,id) : S.Value}:
  +i = S.bits64(id)
  +n = S.rows(rows)
  +row = S.row_at(rows,i)
  +absent = T.logic(Cmp.is_lt(Z.compare(i,0n)),Cmp.is_ge(Z.compare(i,n)))
  +env = C.inputs(data,rows,id)
  %translate(p,data,row,Nat.is_lt(i,n),env) :
    {G.eval(C.tree(),env,p) == S.choose(absent,missing(),_) : S.Value} {==}

def model(+data: List<&2,Nat>, +row: List<&2,Nat>, +inside: Bool) ->
  {S.bind(S.within(inside,S.Good{S.Row{row}}),+v =>
    S.choose(S.binary(S.And{},S.Exact{},S.binary(S.Eq{},S.Exact{},S.member(v,7n),S.word(1n)),
      S.binary(S.SignedGt32{},S.Exact{},S.member(v,3n),S.word(0n))),
      S.calculate(S.Minus{},False{},S.Exact{},S.word(0n),S.widen32(S.member(v,3n))),
      masked(M.callee0(S.apply(~S.subview,S.view(data),S.apply(~S.pair,
        S.widen32(S.member(v,1n)),S.widen32(S.member(v,2n)))))))) ==
    token(S.Exact{},data,row,inside) : S.Value}:
  match inside:
    case True{}: {==}
    case False{}: {==}

def extract(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat) ->
  {M.run(data,rows,id) == run(S.Exact{},data,rows,id) : S.Value}:
  +i = S.bits64(id)
  +n = S.rows(rows)
  +absent = T.logic(Cmp.is_lt(Z.compare(i,0n)),Cmp.is_ge(Z.compare(i,n)))
  %model(data,S.row_at(rows,i),Nat.is_lt(i,n)) :
    {M.run(data,rows,id) == S.choose(absent,missing(),_) : S.Value} {==}

def agreement(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat) ->
  {M.run(data,rows,id) == G.eval(C.tree(),C.inputs(data,rows,id),S.Exact{}) : S.Value}:
  Equal.trans(S.Value,M.run(data,rows,id),run(S.Exact{},data,rows,id),
    G.eval(C.tree(),C.inputs(data,rows,id),S.Exact{}),extract(data,rows,id),
    Equal.sym(S.Value,G.eval(C.tree(),C.inputs(data,rows,id),S.Exact{}),run(S.Exact{},data,rows,id),
      project(data,rows,id,S.Exact{})))
