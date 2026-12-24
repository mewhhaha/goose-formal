import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bits.bend as B
import ./Goose.bend as G
import ./Capture.bend as C
import ./RootLists.bend as L
import ./RootAdd.bend as A
import ./Wasm.bend as W
import ./Target.bend as Target

def parts() -> {Target.code() == A.opening(A.body(),A.closing()) : W.Code}:
  {==}

def begun(+tail: W.Code, +last: W.Code, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +record: Nat,
          +p: Nat, +q: Nat, +r: Nat, +a: Nat, +b: Nat, +c: Nat, +m: Nat) ->
  {W.run_lists(A.opening(tail,last),L.entry(False{},W.Mutable{record,0n,L.fields(rows,xs,ys,p,q,r)},a,b,c),m,140n) ==
   A.run(False{},W.BaseLocals{},A.opening(tail,last),W.Mutable{record,0n,L.fields(rows,xs,ys,p,q,r)},L.fields(rows,xs,ys,p,q,r),a,b,c,m) : S.Value}:
  {==}

def executed(+rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +record: Nat,
           +p: Nat, +q: Nat, +r: Nat, +a: Nat, +b: Nat, +c: Nat, +m: Nat) ->
  {W.run_lists(Target.code(),L.entry(False{},W.Mutable{record,0n,L.fields(rows,xs,ys,p,q,r)},a,b,c),m,140n) ==
   L.add_source(L.first(xs,ys,a,L.key_index(a),Z.compare(a,0n)),rows,xs,ys,a,b,c) : S.Value}:
  +owner : W.Slot = W.Mutable{record,0n,L.fields(rows,xs,ys,p,q,r)}
  +answer = L.add_source(L.first(xs,ys,a,L.key_index(a),Z.compare(a,0n)),rows,xs,ys,a,b,c)
  %Equal.sym(W.Code,Target.code(),A.opening(A.body(),A.closing()),parts()) : {W.run_lists(_,L.entry(False{},owner,a,b,c),m,140n) == answer : S.Value}
    A.joined(W.run_lists(A.opening(A.body(),A.closing()),L.entry(False{},owner,a,b,c),m,140n),A.run(False{},W.BaseLocals{},A.opening(A.body(),A.closing()),owner,L.fields(rows,xs,ys,p,q,r),a,b,c,m),answer,
      begun(A.body(),A.closing(),rows,xs,ys,record,p,q,r,a,b,c,m),A.executed(False{},W.BaseLocals{},rows,xs,ys,record,L.fields(rows,xs,ys,p,q,r),p,q,r,a,b,c,m))

def source(+rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, +c: Nat, +m: Nat) ->
  {G.eval(C.tree(),G.Bind{3n,S.word(c),G.Bind{2n,S.word(b),G.Bind{1n,S.word(a),
     G.Bind{0n,S.put(10n,S.table(rows),S.put(11n,S.table(xs),S.put(12n,S.table(ys),S.blank()))),G.EmptyEnv{}}}}},S.Modulo{m}) ==
   L.add_source(L.first(xs,ys,a,L.key_index(a),Z.compare(a,0n)),rows,xs,ys,a,b,c) : S.Value}:
  {==}

# Exchange the spelling of the inputs before anything runs.
def arranged(+locals: W.Locals, +entry: W.Locals, +env: G.Env, +plain: G.Env, +m: Nat, +answer: S.Value,
             one: {locals == entry : W.Locals}, two: {env == plain : G.Env},
             run: {W.run_lists(Target.code(),entry,m,140n) == answer : S.Value},
             meant: {G.eval(C.tree(),plain,S.Modulo{m}) == answer : S.Value}) ->
  {W.run_lists(Target.code(),locals,m,140n) == G.eval(C.tree(),env,S.Modulo{m}) : S.Value}:
  %Equal.sym(W.Locals,locals,entry,one) : {W.run_lists(Target.code(),_,m,140n) == G.eval(C.tree(),env,S.Modulo{m}) : S.Value}
  %Equal.sym(G.Env,env,plain,two) : {W.run_lists(Target.code(),entry,m,140n) == G.eval(C.tree(),_,S.Modulo{m}) : S.Value}
    A.joined(W.run_lists(Target.code(),entry,m,140n),answer,G.eval(C.tree(),plain,S.Modulo{m}),run,
      Equal.sym(S.Value,G.eval(C.tree(),plain,S.Modulo{m}),answer,meant))

def Target.execution(rows,xs,ys,value,root,kind,record,p,q,r,m):
  +rows = rows
  +xs = xs
  +ys = ys
  +value = value
  +root = root
  +kind = kind
  +record = record
  +p = p
  +q = q
  +r = r
  +m = m
  +a = S.bits64(value)
  +b = S.bits64(root)
  +c = S.bits64(kind)
  arranged(Target.inputs(rows,xs,ys,value,root,kind,record,p,q,r),L.entry(False{},W.Mutable{record,0n,L.fields(rows,xs,ys,p,q,r)},a,b,c),
    C.inputs(rows,xs,ys,value,root,kind),
    G.Bind{3n,S.word(c),G.Bind{2n,S.word(b),G.Bind{1n,S.word(a),
      G.Bind{0n,S.put(10n,S.table(rows),S.put(11n,S.table(xs),S.put(12n,S.table(ys),S.blank()))),G.EmptyEnv{}}}}},m,
    L.add_source(L.first(xs,ys,a,L.key_index(a),Z.compare(a,0n)),rows,xs,ys,a,b,c),{==},{==},
    executed(rows,xs,ys,record,p,q,r,a,b,c,m),source(rows,xs,ys,a,b,c,m))
