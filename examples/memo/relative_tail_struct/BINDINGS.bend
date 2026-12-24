import Base
import ./Goose.bend as G
import ./Semantics.bend as S
import ./Capture.bend as C
import ./Model.bend as M
import ./Contracts.bend as K
import ./RelativeText.bend as W
import ./Rename.bend as R
import ./StorageText.bend as V

# Concrete names in this capture and independently extracted model.
# The shared proofs check these bindings against the executed trees.

# Size query, field scan, root predicate and setter.
def size() -> G.Expr:
  C.body3()

def size_owner() -> Nat:
  11n

def size_id() -> Nat:
  12n

def size_hit() -> Nat:
  13n

def size_at() -> Nat:
  14n

def size_class() -> Nat:
  15n

def size_cursor() -> Nat:
  16n

def size_row() -> Nat:
  17n

def root_owner() -> Nat:
  8n

def root_id() -> Nat:
  9n

def set_owner() -> Nat:
  22n

def set_id() -> Nat:
  23n

def set_shift() -> Nat:
  24n

def set_value() -> Nat:
  25n

def gate() -> G.Expr:
  C.gate3()

def step() -> G.Expr:
  C.step3()

def fold() -> G.Expr:
  C.fold3()

def root() -> G.Expr:
  C.body2()

def setter() -> G.Expr:
  C.body4()

def region(fields: G.Expr) -> G.Expr:
  C.region3(fields)

def query(plan: S.Schedule, +v0: S.Value, +v1: S.Value, +v2: S.Value) -> S.Value:
  M.query6(plan,v0,v1,v2)

def test(+v0: S.Value, +v1: S.Value, +v2: S.Value) -> S.Value:
  M.test6(v0,v1,v2)

def read(+v0: S.Value, +v1: S.Value, +v2: S.Value) -> S.Value:
  M.read6(v0,v1,v2)

def key(+v0: S.Value, +v1: S.Value, +v2: S.Value, +v3: S.Value) -> S.Value:
  M.key6(v0,v1,v2,v3)

def adjust(+v0: S.Value, +v1: S.Value, +v2: S.Value, +answer: S.Value) -> S.Value:
  M.adjust6(v0,v1,v2,answer)

def start(+v0: S.Value, +v1: S.Value, visit: @+r: S.Value -> @+i: S.Value -> @+a: S.Value -> S.Value) -> S.Value:
  M.start6(v0,v1,visit)

def cached(+v0: S.Value, +v1: S.Value, +v2: S.Value) -> S.Value:
  M.fn712270(v0,v1,v2)

def root_index() -> Nat:
  2n

def setter_index() -> Nat:
  4n

def checks() -> Bool:
  True{}

# The guarded scan nested in cc_self_run.
def slot(k: Nat) -> Nat:
  match k:
    case 0n: 33n
    case 1n: 34n
    case 2n: 2n
    case 3n: 3n
    case 4n: 4n
    case 5n: 35n
    case 6n: 36n
    case 7n: 11n
    case 8n: 12n
    case 21n: 22n
    case 22n: 23n
    case 23n: 24n
    case 24n: 25n
    case _: 10n+k

def guarded() -> G.Expr:
  C.body7()

def get_body() -> G.Expr:
  C.body1()

def get_index() -> Nat:
  1n

def size_index() -> Nat:
  3n

def scan_walk(n: Nat,+p: S.Value,+i: S.Value,+state: S.Value) -> S.Value:
  M.walk14(n,p,i,state)

def scan_done(+p: S.Value,+i: S.Value,+state: S.Value) -> S.Value:
  M.done14(p,i,state)

def scan_move(+p: S.Value,+i: S.Value,+field: S.Value,+link: S.Value,+text: S.Value,+ok: S.Value) -> S.Value:
  M.move14(p,i,field,link,text,ok)

def width(+p: S.Value,+i: S.Value) -> S.Value:
  M.fn712481(p,i)

def guard_model(+p: S.Value,+i: S.Value) -> S.Value:
  M.fn713000(p,i)

# Constant ordinals are determined independently by each capture.
def ty_struct() -> Nat:
  0n

def ty_int() -> Nat:
  3n

def ty_ref() -> Nat:
  4n

def ty_array() -> Nat:
  5n

def a_var() -> Nat:
  8n

def f_pad() -> Nat:
  11n

def tf_optional() -> Nat:
  14n

def type_u8() -> Nat:
  15n

def ty_bool() -> Nat:
  16n

# Image query, field scan and direct array edge.
def image_owner() -> Nat:
  86n

def image_id() -> Nat:
  87n

def image_type() -> Nat:
  88n

def image_cursor() -> Nat:
  89n

def image_row() -> Nat:
  90n

def pad_index() -> Nat:
  11n

def image_index() -> Nat:
  13n

def image() -> G.Expr:
  C.body13()

def search(plan: S.Schedule, +v0: S.Value, +v1: S.Value) -> S.Value:
  M.search5(plan,v0,v1)

def begin(+v0: S.Value, +v1: S.Value, child: @+r: S.Value -> @+key: S.Value -> S.Value, scan: @+i: S.Value -> S.Value) -> S.Value:
  M.begin5(v0,v1,child,scan)

# Lexical environment at the two calls inside cc_image_type.
def type_owner() -> Nat:
  77n

def type_id() -> Nat:
  78n

def type_hit() -> Nat:
  79n

def type_kind() -> Nat:
  82n

def type_answer() -> Nat:
  83n

def type_pair() -> Nat:
  85n

def classify() -> G.Expr:
  C.body11()

def model(xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,i: Nat) -> S.Value:
  M.fn712726(S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),S.word64(i))

# Raw calls receive an already evaluated word.
def self_model(+p: S.Value,+i: S.Value) -> S.Value:
  M.fn713222(p,i)

def image_model(+p: S.Value,+i: S.Value) -> S.Value:
  M.fn712726(p,i)

# The cc_self_run frame around the guarded scan.
def run_owner() -> Nat:
  31n

def run_id() -> Nat:
  32n

def run_array() -> Nat:
  5n

def run_grow() -> Nat:
  12n

def run_child() -> Nat:
  7n

def self_index() -> Nat:
  6n

# The width query keeps its numbering in this function. Its shared proofs
# ask for each slot, constant and callee.
def region_slot(k: Nat) -> Nat:
  match k:
    case 0n: 74n
    case 1n: 75n
    case 2n: 76n
    case 3n: 77n
    case 4n: 78n
    case 31n: 26n
    case 32n: 27n
    case _: 51n+k

def region_mark(k: Nat) -> Nat:
  match k:
    case 1n: 5n
    case 2n: 8n
    case 3n: 7n
    case 4n: 0n
    case 5n: 9n
    case 8n: 6n
    case 13n: 17n
    case _: k

def region_image() -> Nat:
  11n

def region_prepare_index() -> Nat:
  5n

def region_prepare() -> G.Expr:
  C.body5()

def region_structs_gate() -> G.Expr:
  C.gate10a()

def region_structs_step() -> G.Expr:
  C.step10a()

def region_tuples_gate() -> G.Expr:
  C.gate10b()

def region_tuples_step() -> G.Expr:
  C.step10b()

def region_enums_gate() -> G.Expr:
  C.gate10c()

def region_enums_step() -> G.Expr:
  C.step10c()

def region_code() -> G.Expr:
  C.region10(C.fold10a(),C.fold10b(),C.fold10c())

def region_query(plan: S.Schedule,+mode: Nat,+r: S.Value,+i: S.Value,+a: S.Value) -> S.Value:
  M.query1(plan,mode,r,i,a)

def region_test(mode: Nat,+r: S.Value,+i: S.Value,+a: S.Value) -> S.Value:
  M.test1(mode,r,i,a)

# The storage and relative queries are proved with the numbering of their
# own captures. These maps lead from there to this capture and back.
def storage_names() -> R.Moves:
  R.Moves{R.Slot{0n,55n,R.Slot{1n,56n,R.Slot{2n,2n,R.Slot{3n,3n,R.Slot{4n,4n,R.Slot{5n,57n,R.Slot{6n,58n,R.Slot{7n,59n,R.Slot{8n,60n,R.Slot{9n,61n,R.Slot{10n,62n,R.Slot{11n,63n,R.Slot{12n,64n,R.Slot{13n,65n,R.Slot{14n,66n,R.Slot{15n,67n,R.Slot{16n,68n,R.Slot{17n,69n,R.Slot{18n,70n,R.Slot{19n,71n,R.Slot{20n,22n,R.Slot{21n,23n,R.Slot{22n,24n,R.Slot{23n,25n,R.Slot{24n,26n,R.Slot{25n,27n,R.NoSlots{}}}}}}}}}}}}}}}}}}}}}}}}}}},
    R.Slot{0n,8n,R.Slot{1n,1n,R.Slot{2n,9n,R.Slot{3n,4n,R.Slot{4n,5n,R.NoSlots{}}}}}},
    R.Slot{0n,3n,R.Slot{1n,4n,R.Slot{2n,5n,R.Slot{3n,6n,R.Slot{4n,7n,R.Slot{5n,9n,R.Slot{6n,10n,R.Slot{7n,0n,R.Slot{8n,17n,R.Slot{9n,11n,R.NoSlots{}}}}}}}}}}}}

def storage_get() -> G.Expr:
  V.get()

def storage_set() -> G.Expr:
  V.set()

def storage_gate() -> G.Expr:
  V.gate()

def storage_step() -> G.Expr:
  V.step()

def storage_region() -> G.Expr:
  V.region()

def storage_rules() -> K.Rules:
  K.CheckCall{1n, G.Binary{S.And{}, G.Binary{S.Lt{}, G.Name{3n}, G.Length{G.Member{2n, 5n}}}, G.Binary{S.Lt{}, G.Name{3n}, G.Power{31n}}}, 
    K.CheckCall{2n, G.Binary{S.And{}, G.Binary{S.Lt{}, G.Name{17n}, G.Length{G.Member{16n, 5n}}}, G.Binary{S.Lt{}, G.Name{17n}, G.Power{31n}}}, 
    K.CheckCall{3n, G.Binary{S.And{}, G.Binary{S.Lt{}, G.Name{21n}, G.Length{G.Member{20n, 5n}}}, G.Binary{S.Lt{}, G.Name{21n}, G.Power{31n}}}, 
    K.CheckCall{4n, G.Binary{S.And{}, G.Binary{S.Lt{}, G.Name{25n}, G.Length{G.Member{24n, 5n}}}, G.Binary{S.Lt{}, G.Name{25n}, G.Power{31n}}}, K.NoChecks{}}}}}

def storage_model(plan: S.Schedule,+r: S.Value,+i: S.Value) -> S.Value:
  M.query10(plan,r,i)

def relative_names() -> R.Moves:
  R.Moves{R.Slot{0n,111n,R.Slot{1n,112n,R.Slot{2n,113n,R.Slot{3n,114n,R.Slot{4n,2n,R.Slot{5n,3n,R.Slot{6n,4n,R.Slot{7n,115n,R.Slot{8n,116n,R.Slot{9n,117n,R.Slot{10n,118n,R.Slot{11n,119n,R.Slot{12n,80n,R.Slot{13n,81n,R.Slot{14n,120n,R.Slot{15n,121n,R.Slot{16n,122n,R.Slot{17n,123n,R.Slot{18n,124n,R.Slot{19n,68n,R.Slot{20n,69n,R.Slot{21n,70n,R.Slot{22n,71n,R.Slot{23n,22n,R.Slot{24n,23n,R.Slot{25n,24n,R.Slot{26n,25n,R.Slot{27n,26n,R.Slot{28n,27n,R.NoSlots{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}},
    R.Slot{0n,14n,R.Slot{1n,1n,R.Slot{2n,12n,R.Slot{3n,9n,R.Slot{4n,4n,R.Slot{5n,5n,R.NoSlots{}}}}}}},
    R.Slot{0n,4n,R.Slot{1n,5n,R.Slot{2n,6n,R.Slot{3n,7n,R.Slot{4n,0n,R.Slot{5n,9n,R.Slot{6n,17n,R.Slot{7n,11n,R.Slot{8n,18n,R.NoSlots{}}}}}}}}}}}

def relative_get() -> G.Expr:
  W.get()

def relative_set() -> G.Expr:
  W.set()

def relative_gate() -> G.Expr:
  W.gate()

def relative_step() -> G.Expr:
  W.step()

def relative_region() -> G.Expr:
  W.region()

def relative_rules() -> K.Rules:
  K.CheckCall{1n, G.Binary{S.And{}, G.Binary{S.Lt{}, G.Name{5n}, G.Length{G.Member{4n, 5n}}}, G.Binary{S.Lt{}, G.Name{5n}, G.Power{31n}}}, 
    K.CheckCall{3n, G.Binary{S.And{}, G.Binary{S.Lt{}, G.Name{20n}, G.Length{G.Member{19n, 5n}}}, G.Binary{S.Lt{}, G.Name{20n}, G.Power{31n}}}, 
    K.CheckCall{4n, G.Binary{S.And{}, G.Binary{S.Lt{}, G.Name{24n}, G.Length{G.Member{23n, 5n}}}, G.Binary{S.Lt{}, G.Name{24n}, G.Power{31n}}}, 
    K.CheckCall{5n, G.Binary{S.And{}, G.Binary{S.Lt{}, G.Name{28n}, G.Length{G.Member{27n, 5n}}}, G.Binary{S.Lt{}, G.Name{28n}, G.Power{31n}}}, K.NoChecks{}}}}}

def relative_load(+r: S.Value,+i: S.Value,+k: S.Value) -> S.Value:
  M.fn712270(r,i,k)

def relative_save(+r: S.Value,+i: S.Value,+k: S.Value,+b: S.Value) -> S.Value:
  M.fn712340(r,i,k,b)

def relative_model(plan: S.Schedule,+r: S.Value,+i: S.Value,+own: S.Value,+t: S.Value) -> S.Value:
  M.query12(plan,r,i,own,t)

# The tail search, named by the numbers of its own capture. A caller
# gives the same names to the slots of its nested call.
def tail0() -> Nat:
  0n

def tail1() -> Nat:
  1n

def tail2() -> Nat:
  2n

def tail3() -> Nat:
  3n

def tail4() -> Nat:
  4n

def tail5() -> Nat:
  5n

def tail6() -> Nat:
  6n

def tail7() -> Nat:
  7n

def tail8() -> Nat:
  8n

def tail9() -> Nat:
  9n

def tail11() -> Nat:
  11n

def tail12() -> Nat:
  12n

def tail28() -> Nat:
  28n

def tail29() -> Nat:
  29n

def tail30() -> Nat:
  30n

def tail31() -> Nat:
  31n

def tail32() -> Nat:
  32n

def tail47() -> Nat:
  47n

def tail48() -> Nat:
  48n

def tail49() -> Nat:
  49n

def tail50() -> Nat:
  50n

def tail51() -> Nat:
  51n

def tail52() -> Nat:
  52n

def tail53() -> Nat:
  53n

def tail54() -> Nat:
  54n

def tail55() -> Nat:
  55n

def tail56() -> Nat:
  56n

def tail68() -> Nat:
  68n

def tail69() -> Nat:
  69n

def tail70() -> Nat:
  70n

def tail71() -> Nat:
  71n

def tail72() -> Nat:
  72n

def tail73() -> Nat:
  73n

def tail74() -> Nat:
  74n

def tail75() -> Nat:
  75n

def tail106() -> Nat:
  106n

def tail107() -> Nat:
  107n

def tail108() -> Nat:
  108n

def tail109() -> Nat:
  109n

def tail110() -> Nat:
  110n

def tail111() -> Nat:
  111n

def tail112() -> Nat:
  112n

def tail113() -> Nat:
  113n

def tail125() -> Nat:
  125n

def tail126() -> Nat:
  126n

def tail127() -> Nat:
  127n

def tail128() -> Nat:
  128n

def tail129() -> Nat:
  129n

def tail130() -> Nat:
  130n

def tail131() -> Nat:
  131n

def tail_call0() -> Nat:
  0n

def tail_call1() -> Nat:
  1n

def tail_call2() -> Nat:
  2n

def tail_call3() -> Nat:
  3n

def tail_call6() -> Nat:
  6n

def tail_call8() -> Nat:
  8n

def tail_call9() -> Nat:
  9n

def tail_call10() -> Nat:
  10n

def tail_call14() -> Nat:
  14n

def tail_mark0() -> Nat:
  0n

def tail_mark5() -> Nat:
  5n

def tail_mark11() -> Nat:
  11n

def tail_mark12() -> Nat:
  12n

def tail_mark13() -> Nat:
  13n

def tail_code1() -> G.Expr:
  C.body1()

def tail_code2() -> G.Expr:
  C.body2()

def tail_code3() -> G.Expr:
  C.body3()

def tail_code6() -> G.Expr:
  C.body6()

def tail_code8() -> G.Expr:
  C.body8()

def tail_code9() -> G.Expr:
  C.body9()

def tail_code10() -> G.Expr:
  C.body10()

def tail_code14() -> G.Expr:
  C.body14()

def tail_storage() -> G.Expr:
  C.region8(C.fold8())

def tail_relative() -> G.Expr:
  C.region14(C.fold14())

def tail_region(fields: G.Expr) -> G.Expr:
  C.region0(fields)

def tail_loop() -> G.Expr:
  C.fold0()

def tail_gate() -> G.Expr:
  C.gate0()

# The tail query of the model.
def tail_level(+c: Nat,+r: S.Value,+i: S.Value,child: @+r: S.Value -> @+i: S.Value -> S.Value) -> S.Value:
  M.level0(c,r,i,child)

def tail_model(depth: Nat,+c: Nat,+r: S.Value,+i: S.Value) -> S.Value:
  M.query0(depth,c,r,i)

def tail_scan(n: Nat,+r: S.Value,+j: S.Value,+i: S.Value) -> S.Value:
  M.scan0(n,r,j,i)

def tail_visit(+r: S.Value,+j: S.Value,+i: S.Value) -> S.Value:
  M.visit0(r,j,i)
