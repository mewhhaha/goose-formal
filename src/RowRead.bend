import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./RowMatch.bend as F

# Direct column reads and bound row values have the same behavior on
# all paths. A failed read cannot serve as a nonmatching row.
def item(ok: Bool, row: List<&2,Nat>) -> S.Value:
  S.within(ok,S.Good{S.Row{row}})

def cell(direct: Bool, +ok: Bool, +row: List<&2,Nat>, +key: Nat) -> S.Value:
  Bool.pick(S.Value,direct,S.within(ok,S.word(S.cell(row,key))),S.member(item(ok,row),key))

def test(f: F.Filter, primary: S.Value, direct: Bool, ok: Bool, row: List<&2,Nat>) -> S.Value:
  match f:
    case F.Any{}: primary
    case F.Negative{c}: S.binary(S.And{},S.Exact{},primary,
      S.binary(S.SignedLt{},S.Exact{},cell(direct,ok,row,c),S.word(0n)))
    case F.Nonnegative{c}: S.binary(S.And{},S.Exact{},primary,
      S.binary(S.SignedGe{},S.Exact{},cell(direct,ok,row,c),S.word(0n)))
    case F.Equals{c,x}: S.binary(S.And{},S.Exact{},primary,
      S.binary(S.Eq{},S.Exact{},cell(direct,ok,row,c),S.word(x)))

def output(out: F.Output, direct: Bool, ok: Bool, row: List<&2,Nat>) -> S.Value:
  match out:
    case F.Present{}: S.bit(True{})
    case F.Field{c}: cell(direct,ok,row,c)

def read(q: F.Query, +direct: Bool, +ok: Bool, +row: List<&2,Nat>, rest: S.Value) -> S.Value:
  match q:
    case F.Find{k,x,f,out,miss}:
      +key = S.binary(S.Eq{},S.Exact{},cell(direct,ok,row,k),S.word(x))
      +v = Bool.pick(S.Value,direct,S.bit(True{}),item(ok,row))
      S.choose(S.seq(v,test(f,key,direct,ok,row)),S.seq(v,output(out,direct,ok,row)),rest)

def predicate(a: Bool, +b: Bool) ->
  {S.choose(S.bit(a),S.bit(b),S.bit(False{})) == S.bit(Bool.and(a,b)) : S.Value}:
  match a:
    case True{}: {==}
    case False{}: {==}

def single(a: Bool) -> {S.bit(a) == S.bit(Bool.and(a,True{})) : S.Value}:
  match a:
    case True{}: {==}
    case False{}: {==}

def second(f: F.Filter, +primary: Bool, +row: List<&2,Nat>) ->
  {test(f,S.bit(primary),False{},True{},row) == S.bit(Bool.and(primary,F.check(f,row))) : S.Value}:
  match f:
    case F.Any{}: single(primary)
    case F.Negative{+c}: predicate(primary,Cmp.is_lt(Z.compare(S.cell(row,c),0n)))
    case F.Nonnegative{+c}: predicate(primary,Cmp.is_ge(Z.compare(S.cell(row,c),0n)))
    case F.Equals{+c,+x}: predicate(primary,Nat.is_eq(S.cell(row,c),x))

def result(+k: Nat, +x: Nat, +f: F.Filter, out: F.Output, +miss: S.Atom,
           direct: Bool, +row: List<&2,Nat>) ->
  {output(out,direct,True{},row) == S.Good{F.result(F.Find{k,x,f,out,miss},row)} : S.Value}:
  match out direct:
    case F.Present{} _: {==}
    case F.Field{c} True{}: {==}
    case F.Field{c} False{}: {==}

def selected(+k: Nat, +x: Nat, +f: F.Filter, +out: F.Output, +miss: S.Atom,
             +row: List<&2,Nat>, +rest: S.Value) ->
  {read(F.Find{k,x,f,out,miss},False{},True{},row,rest) ==
   F.decide(F.Find{k,x,f,out,miss},row,rest) : S.Value}:
  +a = Nat.is_eq(S.cell(row,k),x)
  +q : F.Query = F.Find{k,x,f,out,miss}
  %result(k,x,f,out,miss,False{},row) :
    {read(q,False{},True{},row,rest) == S.choose(S.bit(F.accepts(q,row)),_,rest) : S.Value}
  %second(f,a,row) : {read(q,False{},True{},row,rest) ==
     S.choose(_,output(out,False{},True{},row),rest) : S.Value}
    {==}

def local(+q: F.Query, ok: Bool, +row: List<&2,Nat>, +rest: S.Value) ->
  {read(q,False{},ok,row,rest) == S.within(ok,F.decide(q,row,rest)) : S.Value}:
  match q ok:
    case F.Find{+k,+x,+f,+out,+miss} True{}: selected(k,x,f,out,miss,row,rest)
    case F.Find{k,x,f,out,miss} False{}: {==}

def direct(+k: Nat, +x: Nat, +out: F.Output, +miss: S.Atom, ok: Bool, +row: List<&2,Nat>, +rest: S.Value) ->
  {read(F.Find{k,x,F.Any{},out,miss},True{},ok,row,rest) ==
   S.within(ok,F.decide(F.Find{k,x,F.Any{},out,miss},row,rest)) : S.Value}:
  match ok:
    case False{}: {==}
    case True{}:
      +q : F.Query = F.Find{k,x,F.Any{},out,miss}
      %result(k,x,F.Any{},out,miss,True{},row) :
        {read(q,True{},True{},row,rest) == S.choose(S.bit(F.accepts(q,row)),_,rest) : S.Value}
      %single(Nat.is_eq(S.cell(row,k),x)) : {read(q,True{},True{},row,rest) ==
         S.choose(_,output(out,True{},True{},row),rest) : S.Value}
        {==}

def Admitted(plain: Bool, q: F.Query) -> Type:
  match plain q:
    case False{} _: Unit
    case True{} F.Find{k,x,F.Any{},out,miss}: Unit
    case True{} _: Empty

def agree(plain: Bool, +q: F.Query, +ok: Bool, +row: List<&2,Nat>, +rest: S.Value, proof: Admitted(plain,q)) ->
  {read(q,plain,ok,row,rest) == S.within(ok,F.decide(q,row,rest)) : S.Value}:
  match plain q:
    case False{} +query: local(query,ok,row,rest)
    case True{} F.Find{+k,+x,F.Any{},+out,+miss}: direct(k,x,out,miss,ok,row,rest)
    case True{} F.Find{k,x,F.Negative{c},out,miss}: match proof:
    case True{} F.Find{k,x,F.Nonnegative{c},out,miss}: match proof:
    case True{} F.Find{k,x,F.Equals{c,y},out,miss}: match proof:
