import Base
import ./LAWS.bend as L
import ./Model.bend as Model
import ./NameMachine.bend as M
import ./PROOF.bend as User
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Target.bend as Target
import ./TextReport.bend as R
import ./Token.bend as T
import ./TokenCompare.bend as K
import ./Wasm.bend as W
import ./Window.bend as V

def hit(data: List<&2,Nat>, rows: List<&2,List<&2,Nat>>, id: Nat) -> S.Value:
  V.view(K.part(data,S.row_at(rows,id)))

# Two empty exits and one checked token slice. Feed the view to the
# remaining appends, propagating each bounds fault instead of calling.
def extract(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat, +x: S.Value, +y: S.Value,
            f: @+v:S.Value -> S.Value, abort: {S.Fault{} == f(S.Fault{}) : S.Value},
            +empty: {x == f(S.view(Nil{})) : S.Value}, good: {y == f(hit(data,rows,id)) : S.Value}) ->
  {M.lookup(data,rows,id,x,x,y) == f(T.expected(data,rows,id)) : S.Value}:
  %T.branches(Cmp.is_lt(Z.compare(id,0n)),Cmp.is_ge(Z.compare(id,S.rows(rows))),
              data,S.row_at(rows,id),Nat.is_lt(id,S.rows(rows))) :
    {M.lookup(data,rows,id,x,x,y) == f(_) : S.Value}
  M.read(data,rows,id,x,x,y,f,abort,empty,empty,_ => _ => good)

def end(+order: Cmp, record: Nat, token: Nat, buffer: S.Value, reason: S.Value) -> S.Value:
  out = L.extend(buffer,L.separator(),reason)
  K.checked(order,R.trace(134n,record,token,S.argument(out)))

def sent(token: Nat, prefix: S.Value, extra: Bool, param: S.Value, reason: S.Value) -> S.Value:
  middle = S.bind(prefix,+v => S.choose(S.bit(extra),L.extend(v,L.parameter(),param),v))
  S.bind(L.extend(middle,L.separator(),reason),+v => R.args(token,S.argument(v)))

def skip(+record: Nat, +token: Nat, +prefix: S.Value, param: S.Value, +reason: S.Value) ->
  {end(LT{},record,token,prefix,reason) == sent(token,prefix,False{},param,reason) : S.Value}:
  match prefix:
    case S.Fault{}: {==}
    case S.Good{v}: R.done(134n,record,token,L.extend(S.Good{v},L.separator(),reason))

def include_name(+record: Nat, +token: Nat, +prefix: S.Value, +param: S.Value, +reason: S.Value) ->
  {end(LT{},record,token,L.extend(prefix,L.parameter(),param),reason) ==
   sent(token,prefix,True{},param,reason) : S.Value}:
  match prefix:
    case S.Fault{}: {==}
    case S.Good{v}:
      R.done(134n,record,token,L.extend(L.extend(S.Good{v},L.parameter(),param),L.separator(),reason))

def stopped(+token: Nat, +before: S.Value, +reason: S.Value) ->
  {S.Fault{} == S.bind(L.extend(S.apply(~S.splice,before,S.Fault{}),L.separator(),reason),
                        +v => R.args(token,S.argument(v))) : S.Value}:
  match before:
    case S.Fault{}: {==}
    case S.Good{a}: {==}

def abort(+token: Nat, +prefix: S.Value, +reason: S.Value) ->
  {S.Fault{} == sent(token,prefix,True{},S.Fault{},reason) : S.Value}:
  match prefix:
    case S.Fault{}: {==}
    case S.Good{v}: stopped(token,S.apply(~S.splice,S.Good{v},S.part(S.view(L.parameter()))),reason)

# The final bounds check reads the function node again. The optional
# parameter's own node is checked only on the nonnegative path.
def second(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +order: Cmp, +record: Nat, +token: Nat,
           found: Cmp, +p: Nat, +prefix: S.Value, +reason: S.Value) -> S.Value:
  +x = end(order,record,token,L.extend(prefix,L.parameter(),S.part(S.view(Nil{}))),reason)
  y = end(order,record,token,L.extend(prefix,L.parameter(),S.part(hit(data,rows,p))),reason)
  K.checked(found,M.lookup(data,rows,p,x,x,y))

def parameter(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +record: Nat, +token: Nat,
              +found: Cmp, +p: Nat, +prefix: S.Value, +reason: S.Value) ->
  {second(data,rows,LT{},record,token,found,p,prefix,reason) ==
   sent(token,prefix,True{},L.lookup(data,rows,Cmp.is_lt(found),p),reason) : S.Value}:
  match found:
    case EQ{}: abort(token,prefix,reason)
    case GT{}: abort(token,prefix,reason)
    case LT{}:
      +a = S.part(S.view(Nil{}))
      +b = S.part(hit(data,rows,p))
      extract(data,rows,p,end(LT{},record,token,L.extend(prefix,L.parameter(),a),reason),
        end(LT{},record,token,L.extend(prefix,L.parameter(),b),reason),
        +v => sent(token,prefix,True{},S.part(v),reason),abort(token,prefix,reason),
        include_name(record,token,prefix,a,reason),include_name(record,token,prefix,b,reason))

def initial(first: S.Value) -> S.Value:
  L.extend(S.buffer(Nil{}),L.intro(),S.part(first))

def branch(data: List<&2,Nat>, rows: List<&2,List<&2,Nat>>, +order: Cmp, +record: Nat, +token: Nat,
           guard: Cmp, found: Cmp, p: Nat, +first: S.Value, +reason: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_lt(guard)),end(order,record,token,initial(first),reason),
           second(data,rows,order,record,token,found,p,initial(first),reason))

def append(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +record: Nat, +token: Nat,
           +guard: Cmp, +found: Cmp, +p: Nat, +first: S.Value, +reason: S.Value) ->
  {branch(data,rows,LT{},record,token,guard,found,p,first,reason) ==
   L.report(S.word(token),S.part(first),Cmp.is_ge(guard),L.lookup(data,rows,Cmp.is_lt(found),p),reason) : S.Value}:
  match guard:
    case LT{}: skip(record,token,initial(first),L.lookup(data,rows,Cmp.is_lt(found),p),reason)
    case EQ{}: parameter(data,rows,record,token,found,p,initial(first),reason)
    case GT{}: parameter(data,rows,record,token,found,p,initial(first),reason)

def body(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +order: Cmp, +record: Nat, +token: Nat,
         +guard: Cmp, +found: Cmp, +p: Nat, +reason: S.Value) -> S.Value:
  +x = branch(data,rows,order,record,token,guard,found,p,S.view(Nil{}),reason)
  y = branch(data,rows,order,record,token,guard,found,p,hit(data,rows,token),reason)
  K.checked(order,M.lookup(data,rows,token,x,x,y))

def assembled(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +order: Cmp, +record: Nat,
              +token: Nat, +guard: Cmp, +found: Cmp, +p: Nat, +reason: List<&2,Nat>) ->
  {body(data,rows,order,record,token,guard,found,p,S.part(S.view(reason))) ==
   L.message(data,rows,Cmp.is_lt(order),token,Cmp.is_ge(guard),Cmp.is_lt(found),p,reason) : S.Value}:
  match order:
    case EQ{}: {==}
    case GT{}: {==}
    case LT{}:
      +last = S.part(S.view(reason))
      +a = S.view(Nil{})
      +b = hit(data,rows,token)
      extract(data,rows,token,branch(data,rows,LT{},record,token,guard,found,p,a,last),
        branch(data,rows,LT{},record,token,guard,found,p,b,last),
        +v => L.report(S.word(token),S.part(v),Cmp.is_ge(guard),L.lookup(data,rows,Cmp.is_lt(found),p),last),{==},
        append(data,rows,record,token,guard,found,p,a,last),append(data,rows,record,token,guard,found,p,b,last))

def Target.execution(data,rows,nodes,i,j,reason,ptr5,record,data0,header0,data1,header1,data2,header2,image0,image1,image2,m):
  +data = data
  +rows = rows
  +nodes = nodes
  +i = i
  +j = j
  +reason = reason
  +record = record
  +ls = Target.inputs(data,rows,nodes,i,j,reason,ptr5,record,data0,header0,data1,header1,data2,header2,image0,image1,image2)
  +a = Nat.cmp(i,S.rows(nodes))
  +b = Nat.cmp(j,S.rows(nodes))
  +c = Z.compare(j,0n)
  +token = L.token(nodes,i)
  +param = L.token(nodes,j)
  %Equal.sym(S.Value,Model.run(data,rows,nodes,i,j,reason),
    L.message(data,rows,Cmp.is_lt(a),token,Cmp.is_ge(c),Cmp.is_lt(b),param,reason),
    L.text(data,rows,nodes,i,j,reason)) :
    {W.run_text_report(Target.code(),ls,m,134n) == _ : S.Value}
  assembled(data,rows,a,record,token,c,b,param,reason)
