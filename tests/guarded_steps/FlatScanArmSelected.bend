import Base
import ./FlatScanArm.bend as A
import ./FlatScanEntry.bend as E
import ./FlatScanField.bend as B
import ./FlatScanFold.bend as F
import ./FlatScanRule.bend as Z
import ./Goose.bend as G
import ./ImageTypeRule.bend as X
import ./RegionCache.bend as C
import ./Semantics.bend as S
import ./TailRule.bend as K

def flag(xs: K.Rows(),ys: K.Rows(),b: Bool) -> S.Value:
  X.value(xs,X.Flagged{b,ys})

def scope(+xs: K.Rows(),+ys: K.Rows(),e: G.Env,n: Nat,b: Bool) -> G.Env:
  A.renew(e,n,flag(xs,ys,b),E.record(xs,ys))

def issued(+s: Bool,+xs: K.Rows(),a: Z.Action) -> S.Value:
  match a:
    case Z.Fault{}: S.Fault{}
    case Z.More{j,b,zs}: F.reply(s,xs,zs,j,b,False{})
    case Z.Finished{j,b,ok,zs}: F.reply(s,xs,zs,j,b,True{})

# A successful image test skips the other three queries. Its returned
# rows and the true relative bit are the inputs to the following field.
def success(+s: Bool,+xs: K.Rows(),+ys: K.Rows(),+fx: G.Expr,+wd: G.Expr,+fr: G.Expr,
            +p: S.Policy,+e: G.Env,+k: Nat,+v: S.Value,yes: {v == flag(xs,ys,True{}) : S.Value}) ->
  {A.after_image(s,fx,wd,fr,p,e,k,v) == flag(xs,ys,False{}) : S.Value}:
  %Equal.sym(S.Value,v,flag(xs,ys,True{}),yes) : {A.after_image(s,fx,wd,fr,p,e,k,_) == flag(xs,ys,False{}) : S.Value}
  {==}

def continue_image(+s: Bool,+xs: K.Rows(),+ys: K.Rows(),+fx: G.Expr,+wd: G.Expr,+fr: G.Expr,
                   +p: S.Policy,+e: G.Env,+k: Nat,+v: S.Value,no: {v == flag(xs,ys,False{}) : S.Value}) ->
  {A.after_image(s,fx,wd,fr,p,e,k,v) == A.backing(s,fx,wd,fr,p,scope(xs,ys,e,51n,True{}),E.record(xs,ys),k) : S.Value}:
  +out = A.backing(s,fx,wd,fr,p,scope(xs,ys,e,51n,True{}),E.record(xs,ys),k)
  %Equal.sym(S.Value,v,flag(xs,ys,False{}),no) : {A.after_image(s,fx,wd,fr,p,e,k,_) == out : S.Value}
  {==}

def unfixed(+s: Bool,+xs: K.Rows(),+ys: K.Rows(),+wd: G.Expr,+p: S.Policy,+e: G.Env,+k: Nat,+v: S.Value,
            no: {v == flag(xs,ys,False{}) : S.Value}) ->
  {A.after_fixed(s,wd,p,e,k,v) == flag(xs,ys,True{}) : S.Value}:
  %Equal.sym(S.Value,v,flag(xs,ys,False{}),no) : {A.after_fixed(s,wd,p,e,k,_) == flag(xs,ys,True{}) : S.Value}
  {==}

def fixed(+s: Bool,+xs: K.Rows(),+ys: K.Rows(),+wd: G.Expr,+p: S.Policy,+e: G.Env,+k: Nat,+v: S.Value,
          yes: {v == flag(xs,ys,True{}) : S.Value}) ->
  {A.after_fixed(s,wd,p,e,k,v) == A.wide(A.third(s,wd,p,scope(xs,ys,e,70n,False{}),E.record(xs,ys),k)) : S.Value}:
  +out = A.wide(A.third(s,wd,p,scope(xs,ys,e,70n,False{}),E.record(xs,ys),k))
  %Equal.sym(S.Value,v,flag(xs,ys,True{}),yes) : {A.after_fixed(s,wd,p,e,k,_) == out : S.Value}
  {==}

def width(+xs: K.Rows(),+ys: K.Rows(),+w: Nat,+v: S.Value,
          value: {v == C.value(xs,C.Width{w,ys}) : S.Value}) ->
  {A.wide(v) == flag(xs,ys,Nat.is_ne(w,0n)) : S.Value}:
  %Equal.sym(S.Value,v,C.value(xs,C.Width{w,ys}),value) : {A.wide(_) == flag(xs,ys,Nat.is_ne(w,0n)) : S.Value}
  {==}

def reject(+s: Bool,+xs: K.Rows(),+ys: K.Rows(),+fr: G.Expr,+p: S.Policy,+e: G.Env,+k: Nat,+v: S.Value,
           stop: {v == flag(xs,ys,True{}) : S.Value}) ->
  {A.after_size(s,fr,p,e,k,v) == flag(xs,ys,True{}) : S.Value}:
  %Equal.sym(S.Value,v,flag(xs,ys,True{}),stop) : {A.after_size(s,fr,p,e,k,_) == flag(xs,ys,True{}) : S.Value}
  {==}

def compare(+s: Bool,+xs: K.Rows(),+ys: K.Rows(),+fr: G.Expr,+p: S.Policy,+e: G.Env,+k: Nat,+v: S.Value,
            ok: {v == flag(xs,ys,False{}) : S.Value}) ->
  {A.after_size(s,fr,p,e,k,v) == A.last(k,A.fourth(s,fr,p,scope(xs,ys,e,89n,False{}),E.record(xs,ys),k)) : S.Value}:
  +out = A.last(k,A.fourth(s,fr,p,scope(xs,ys,e,89n,False{}),E.record(xs,ys),k))
  %Equal.sym(S.Value,v,flag(xs,ys,False{}),ok) : {A.after_size(s,fr,p,e,k,_) == out : S.Value}
  {==}

def result(+s: Bool,+xs: K.Rows(),+ys: K.Rows(),+j: Nat,+b: Bool,+stop: Bool) ->
  {A.answer(s,j,b,flag(xs,ys,stop)) ==
   issued(s,xs,Bool.pick(Z.Action,stop,Z.Finished{j,b,False{},ys},Z.More{j,True{},ys})) : S.Value}:
  match s stop:
    case True{} True{}: {==}
    case True{} False{}: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

def passed(+s: Bool,+xs: K.Rows(),+ys: K.Rows(),+j: Nat,+b: Bool,+v: S.Value,+stop: Bool,
           same: {v == flag(xs,ys,stop) : S.Value}) ->
  {A.answer(s,j,b,v) ==
   issued(s,xs,Bool.pick(Z.Action,stop,Z.Finished{j,b,False{},ys},Z.More{j,True{},ys})) : S.Value}:
  +out = issued(s,xs,Bool.pick(Z.Action,stop,Z.Finished{j,b,False{},ys},Z.More{j,True{},ys}))
  %Equal.sym(S.Value,v,flag(xs,ys,stop),same) : {A.answer(s,j,b,_) == out : S.Value}
  result(s,xs,ys,j,b,stop)

# The frame may update the table. Read the element index and the
# comparison width from that returned table, preserving a failed load.
def tested(+s: Bool,+xs: K.Rows(),+ys: K.Rows(),+j: Nat,+b: Bool,+same: Bool) ->
  {A.answer(s,j,b,flag(xs,ys,Bool.not(same))) ==
   issued(s,xs,Bool.pick(Z.Action,same,Z.More{j,True{},ys},Z.Finished{j,b,False{},ys})) : S.Value}:
  match same:
    case True{}: passed(s,xs,ys,j,b,flag(xs,ys,False{}),False{},{==})
    case False{}: passed(s,xs,ys,j,b,flag(xs,ys,True{}),True{},{==})

def loaded(+s: Bool,+xs: K.Rows(),+ys: K.Rows(),+j: Nat,+b: Bool,+present: Bool,+w: Nat,+u: Nat) ->
  {A.answer(s,j,b,B.pair(S.binary(S.Ne{},S.Exact{},S.word(w),S.within(present,S.word(u))),E.record(xs,ys))) ==
   issued(s,xs,Bool.pick(Z.Action,present,
     Bool.pick(Z.Action,Nat.is_eq(w,u),Z.More{j,True{},ys},Z.Finished{j,b,False{},ys}),Z.Fault{})) : S.Value}:
  match present:
    case False{}: {==}
    case True{}: tested(s,xs,ys,j,b,Nat.is_eq(w,u))

def framed(+s: Bool,+xs: K.Rows(),+ys: K.Rows(),+j: Nat,+b: Bool,+k: Nat,+w: Nat,+v: S.Value,
           present: {Nat.is_lt(k,S.rows(ys)) == True{} : Bool},
           actual: {v == C.value(xs,C.Width{w,ys}) : S.Value}) ->
  {A.answer(s,j,b,A.last(k,v)) == issued(s,xs,Z.compare(j,b,ys,k,w)) : S.Value}:
  +out = issued(s,xs,Z.compare(j,b,ys,k,w))
  +e = Z.element(ys,k)
  +r = E.record(xs,ys)
  %Equal.sym(S.Value,v,C.value(xs,C.Width{w,ys}),actual) :
    {A.answer(s,j,b,A.last(k,_)) == out : S.Value}
  %Equal.sym(Bool,Nat.is_lt(k,S.rows(ys)),True{},present) :
    {A.answer(s,j,b,B.pair(S.binary(S.Ne{},S.Exact{},S.word(w),B.read(r,5n,S.within(_,S.word(e)),7n)),r)) == out : S.Value}
  loaded(s,xs,ys,j,b,Nat.is_lt(e,S.rows(ys)),w,S.cell(S.row_at(ys,e),7n))
