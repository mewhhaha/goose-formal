import Base
import ./Goose.bend as G
import ./Semantics.bend as S
import ./Capture.bend as C
import ./Model.bend as M
import ./Contracts.bend as K
import ./Rename.bend as R

# Concrete names in this capture and independently extracted model.
# The shared proofs check these bindings against the executed trees.

# Size query, field scan, root predicate and setter.
def size() -> G.Expr:
  C.body4()

def size_owner() -> Nat:
  13n

def size_id() -> Nat:
  14n

def size_hit() -> Nat:
  15n

def size_at() -> Nat:
  16n

def size_class() -> Nat:
  17n

def size_cursor() -> Nat:
  18n

def size_row() -> Nat:
  19n

def root_owner() -> Nat:
  23n

def root_id() -> Nat:
  24n

def set_owner() -> Nat:
  27n

def set_id() -> Nat:
  28n

def set_shift() -> Nat:
  29n

def set_value() -> Nat:
  30n

def gate() -> G.Expr:
  C.gate4()

def step() -> G.Expr:
  C.step4()

def fold() -> G.Expr:
  C.fold4()

def root() -> G.Expr:
  C.body5()

def setter() -> G.Expr:
  C.body6()

def region(fields: G.Expr) -> G.Expr:
  C.region4(fields)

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
  5n

def setter_index() -> Nat:
  6n

def checks() -> Bool:
  True{}

# The guarded scan nested in cc_self_run.
def slot(k: Nat) -> Nat:
  match k:
    case 0n: 44n
    case 1n: 45n
    case 2n: 5n
    case 3n: 6n
    case 4n: 7n
    case 5n: 46n
    case 6n: 47n
    case 7n: 13n
    case 8n: 14n
    case 21n: 27n
    case 22n: 28n
    case 23n: 29n
    case 24n: 30n
    case _: 21n+k

def guarded() -> G.Expr:
  C.body10()

def get_body() -> G.Expr:
  C.body2()

def get_index() -> Nat:
  2n

def size_index() -> Nat:
  4n

def scan_walk(n: Nat,+p: S.Value,+i: S.Value,+state: S.Value) -> S.Value:
  M.walk15(n,p,i,state)

def scan_done(+p: S.Value,+i: S.Value,+state: S.Value) -> S.Value:
  M.done15(p,i,state)

def scan_move(+p: S.Value,+i: S.Value,+field: S.Value,+link: S.Value,+text: S.Value,+ok: S.Value) -> S.Value:
  M.move15(p,i,field,link,text,ok)

def width(+p: S.Value,+i: S.Value) -> S.Value:
  M.fn712481(p,i)

def guard_model(+p: S.Value,+i: S.Value) -> S.Value:
  M.fn713000(p,i)

# Constant ordinals are determined independently by each capture.
def ty_struct() -> Nat:
  4n

def ty_int() -> Nat:
  6n

def ty_ref() -> Nat:
  7n

def ty_array() -> Nat:
  1n

def a_var() -> Nat:
  2n

def f_pad() -> Nat:
  10n

def tf_optional() -> Nat:
  14n

def type_u8() -> Nat:
  15n

def ty_bool() -> Nat:
  16n

# Image query, field scan and direct array edge.
def image_owner() -> Nat:
  35n

def image_id() -> Nat:
  36n

def image_type() -> Nat:
  37n

def image_cursor() -> Nat:
  38n

def image_row() -> Nat:
  39n

def pad_index() -> Nat:
  10n

def image_index() -> Nat:
  8n

def image() -> G.Expr:
  C.body8()

def search(plan: S.Schedule, +v0: S.Value, +v1: S.Value) -> S.Value:
  M.search5(plan,v0,v1)

def begin(+v0: S.Value, +v1: S.Value, child: @+r: S.Value -> @+key: S.Value -> S.Value, scan: @+i: S.Value -> S.Value) -> S.Value:
  M.begin5(v0,v1,child,scan)

# Lexical environment at the two calls inside cc_image_type.
def type_owner() -> Nat:
  3n

def type_id() -> Nat:
  4n

def type_hit() -> Nat:
  8n

def type_kind() -> Nat:
  11n

def type_answer() -> Nat:
  12n

def type_pair() -> Nat:
  34n

def classify() -> G.Expr:
  C.body1()

def model(xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,i: Nat) -> S.Value:
  M.fn712726(S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),S.word64(i))

# Raw calls receive an already evaluated word.
def self_model(+p: S.Value,+i: S.Value) -> S.Value:
  M.fn713222(p,i)

def image_model(+p: S.Value,+i: S.Value) -> S.Value:
  M.fn712726(p,i)

# The cc_self_run frame around the guarded scan.
def run_owner() -> Nat:
  42n

def run_id() -> Nat:
  43n

def run_array() -> Nat:
  1n

def run_grow() -> Nat:
  13n

def run_child() -> Nat:
  10n

def self_index() -> Nat:
  9n

# The width query keeps its numbering in this function. Its shared proofs
# ask for each slot, constant and callee.
def region_slot(k: Nat) -> Nat:
  match k:
    case 0n: 102n
    case 1n: 103n
    case 2n: 104n
    case 3n: 3n
    case 4n: 4n
    case 31n: 31n
    case 32n: 32n
    case _: 64n+k

def region_mark(k: Nat) -> Nat:
  match k:
    case 1n: 1n
    case 2n: 2n
    case 3n: 3n
    case 4n: 4n
    case 5n: 5n
    case 8n: 8n
    case 13n: 18n
    case _: k

def region_image() -> Nat:
  1n

def region_prepare_index() -> Nat:
  7n

def region_prepare() -> G.Expr:
  C.body7()

def region_structs_gate() -> G.Expr:
  C.gate15a()

def region_structs_step() -> G.Expr:
  C.step15a()

def region_tuples_gate() -> G.Expr:
  C.gate15b()

def region_tuples_step() -> G.Expr:
  C.step15b()

def region_enums_gate() -> G.Expr:
  C.gate15c()

def region_enums_step() -> G.Expr:
  C.step15c()

def region_code() -> G.Expr:
  C.region15(C.fold15a(),C.fold15b(),C.fold15c())

def region_query(plan: S.Schedule,+mode: Nat,+r: S.Value,+i: S.Value,+a: S.Value) -> S.Value:
  M.query2(plan,mode,r,i,a)

def region_test(mode: Nat,+r: S.Value,+i: S.Value,+a: S.Value) -> S.Value:
  M.test2(mode,r,i,a)

# The storage and relative queries are proved with the numbering of their
# own captures. These maps lead from there to this capture and back.
def storage_names() -> R.Moves:
  R.Moves{R.Slot{0n,83n,R.Slot{1n,84n,R.Slot{2n,5n,R.Slot{3n,6n,R.Slot{4n,7n,R.Slot{5n,85n,R.Slot{6n,86n,R.Slot{7n,87n,R.Slot{8n,88n,R.Slot{9n,89n,R.Slot{10n,90n,R.Slot{11n,91n,R.Slot{12n,92n,R.Slot{13n,93n,R.Slot{14n,94n,R.Slot{15n,95n,R.Slot{16n,96n,R.Slot{17n,97n,R.Slot{18n,98n,R.Slot{19n,99n,R.Slot{20n,27n,R.Slot{21n,28n,R.Slot{22n,29n,R.Slot{23n,30n,R.Slot{24n,31n,R.Slot{25n,32n,R.NoSlots{}}}}}}}}}}}}}}}}}}}}}}}}}}},
    R.Slot{0n,13n,R.Slot{1n,2n,R.Slot{2n,14n,R.Slot{3n,6n,R.Slot{4n,7n,R.NoSlots{}}}}}},
    R.Slot{0n,6n,R.Slot{1n,7n,R.Slot{2n,1n,R.Slot{3n,8n,R.Slot{4n,3n,R.Slot{5n,5n,R.Slot{6n,9n,R.Slot{7n,4n,R.Slot{8n,18n,R.Slot{9n,10n,R.NoSlots{}}}}}}}}}}}}

def storage_back() -> R.Moves:
  R.Moves{R.Slot{5n,2n,R.Slot{6n,3n,R.Slot{7n,4n,R.Slot{27n,20n,R.Slot{28n,21n,R.Slot{29n,22n,R.Slot{30n,23n,R.Slot{31n,24n,R.Slot{32n,25n,R.Slot{83n,0n,R.Slot{84n,1n,R.Slot{85n,5n,R.Slot{86n,6n,R.Slot{87n,7n,R.Slot{88n,8n,R.Slot{89n,9n,R.Slot{90n,10n,R.Slot{91n,11n,R.Slot{92n,12n,R.Slot{93n,13n,R.Slot{94n,14n,R.Slot{95n,15n,R.Slot{96n,16n,R.Slot{97n,17n,R.Slot{98n,18n,R.Slot{99n,19n,R.NoSlots{}}}}}}}}}}}}}}}}}}}}}}}}}}},
    R.Slot{2n,1n,R.Slot{6n,3n,R.Slot{7n,4n,R.Slot{13n,0n,R.Slot{14n,2n,R.NoSlots{}}}}}},
    R.Slot{4n,7n,R.Slot{6n,0n,R.Slot{7n,1n,R.Slot{1n,2n,R.Slot{8n,3n,R.Slot{3n,4n,R.Slot{5n,5n,R.Slot{9n,6n,R.Slot{10n,9n,R.Slot{18n,8n,R.NoSlots{}}}}}}}}}}}}

def storage_get() -> G.Expr:
  R.move(C.body2(),storage_back())

def storage_set() -> G.Expr:
  R.move(C.body14(),storage_back())

def storage_gate() -> G.Expr:
  R.move(C.gate13(),storage_back())

def storage_step() -> G.Expr:
  R.move(C.step13(),storage_back())

def storage_region() -> G.Expr:
  R.move(C.region13(C.fold13()),storage_back())

def storage_rules() -> K.Rules:
  K.CheckCall{1n, G.Binary{S.And{}, G.Binary{S.Lt{}, G.Name{3n}, G.Length{G.Member{2n, 5n}}}, G.Binary{S.Lt{}, G.Name{3n}, G.Power{31n}}}, 
    K.CheckCall{2n, G.Binary{S.And{}, G.Binary{S.Lt{}, G.Name{17n}, G.Length{G.Member{16n, 5n}}}, G.Binary{S.Lt{}, G.Name{17n}, G.Power{31n}}}, 
    K.CheckCall{3n, G.Binary{S.And{}, G.Binary{S.Lt{}, G.Name{21n}, G.Length{G.Member{20n, 5n}}}, G.Binary{S.Lt{}, G.Name{21n}, G.Power{31n}}}, 
    K.CheckCall{4n, G.Binary{S.And{}, G.Binary{S.Lt{}, G.Name{25n}, G.Length{G.Member{24n, 5n}}}, G.Binary{S.Lt{}, G.Name{25n}, G.Power{31n}}}, K.NoChecks{}}}}}

def storage_model(plan: S.Schedule,+r: S.Value,+i: S.Value) -> S.Value:
  M.query11(plan,r,i)

def relative_names() -> R.Moves:
  R.Moves{R.Slot{0n,124n,R.Slot{1n,125n,R.Slot{2n,126n,R.Slot{3n,127n,R.Slot{4n,5n,R.Slot{5n,6n,R.Slot{6n,7n,R.Slot{7n,128n,R.Slot{8n,129n,R.Slot{9n,130n,R.Slot{10n,131n,R.Slot{11n,132n,R.Slot{12n,9n,R.Slot{13n,10n,R.Slot{14n,133n,R.Slot{15n,134n,R.Slot{16n,135n,R.Slot{17n,136n,R.Slot{18n,137n,R.Slot{19n,96n,R.Slot{20n,97n,R.Slot{21n,98n,R.Slot{22n,99n,R.Slot{23n,27n,R.Slot{24n,28n,R.Slot{25n,29n,R.Slot{26n,30n,R.Slot{27n,31n,R.Slot{28n,32n,R.NoSlots{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}},
    R.Slot{0n,16n,R.Slot{1n,2n,R.Slot{2n,3n,R.Slot{3n,14n,R.Slot{4n,6n,R.Slot{5n,7n,R.NoSlots{}}}}}}},
    R.Slot{0n,7n,R.Slot{1n,1n,R.Slot{2n,8n,R.Slot{3n,3n,R.Slot{4n,4n,R.Slot{5n,5n,R.Slot{6n,18n,R.Slot{7n,10n,R.Slot{8n,0n,R.NoSlots{}}}}}}}}}}}

def relative_back() -> R.Moves:
  R.Moves{R.Slot{5n,4n,R.Slot{6n,5n,R.Slot{7n,6n,R.Slot{27n,23n,R.Slot{28n,24n,R.Slot{29n,25n,R.Slot{30n,26n,R.Slot{31n,27n,R.Slot{32n,28n,R.Slot{96n,19n,R.Slot{97n,20n,R.Slot{98n,21n,R.Slot{99n,22n,R.Slot{9n,12n,R.Slot{10n,13n,R.Slot{124n,0n,R.Slot{125n,1n,R.Slot{126n,2n,R.Slot{127n,3n,R.Slot{128n,7n,R.Slot{129n,8n,R.Slot{130n,9n,R.Slot{131n,10n,R.Slot{132n,11n,R.Slot{133n,14n,R.Slot{134n,15n,R.Slot{135n,16n,R.Slot{136n,17n,R.Slot{137n,18n,R.NoSlots{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}},
    R.Slot{2n,1n,R.Slot{6n,4n,R.Slot{7n,5n,R.Slot{14n,3n,R.Slot{3n,2n,R.Slot{16n,0n,R.NoSlots{}}}}}}},
    R.Slot{4n,4n,R.Slot{7n,0n,R.Slot{1n,1n,R.Slot{8n,2n,R.Slot{3n,3n,R.Slot{5n,5n,R.Slot{10n,7n,R.Slot{18n,6n,R.Slot{0n,8n,R.NoSlots{}}}}}}}}}}}

def relative_get() -> G.Expr:
  R.move(C.body2(),relative_back())

def relative_set() -> G.Expr:
  R.move(C.body14(),relative_back())

def relative_gate() -> G.Expr:
  R.move(C.gate16(),relative_back())

def relative_step() -> G.Expr:
  R.move(C.step16(),relative_back())

def relative_region() -> G.Expr:
  R.move(C.region16(C.fold16()),relative_back())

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
  M.query13(plan,r,i,own,t)

# The tail query of the model.
def tail_level(+c: Nat,+r: S.Value,+i: S.Value,child: @+r: S.Value -> @+i: S.Value -> S.Value) -> S.Value:
  M.level10(c,r,i,child)

def tail_model(depth: Nat,+c: Nat,+r: S.Value,+i: S.Value) -> S.Value:
  M.query10(depth,c,r,i)

def tail_scan(n: Nat,+r: S.Value,+j: S.Value,+i: S.Value) -> S.Value:
  M.scan10(n,r,j,i)

def tail_visit(+r: S.Value,+j: S.Value,+i: S.Value) -> S.Value:
  M.visit10(r,j,i)

# The tail search, named by the numbers of its own capture. A caller
# gives the same names to the slots of its nested call.
def tail0() -> Nat:
  67n

def tail1() -> Nat:
  68n

def tail2() -> Nat:
  5n

def tail3() -> Nat:
  6n

def tail4() -> Nat:
  7n

def tail5() -> Nat:
  69n

def tail6() -> Nat:
  70n

def tail7() -> Nat:
  71n

def tail8() -> Nat:
  23n

def tail9() -> Nat:
  24n

def tail11() -> Nat:
  13n

def tail12() -> Nat:
  14n

def tail28() -> Nat:
  72n

def tail29() -> Nat:
  73n

def tail30() -> Nat:
  74n

def tail31() -> Nat:
  42n

def tail32() -> Nat:
  43n

def tail47() -> Nat:
  75n

def tail48() -> Nat:
  76n

def tail49() -> Nat:
  77n

def tail50() -> Nat:
  78n

def tail51() -> Nat:
  79n

def tail52() -> Nat:
  80n

def tail53() -> Nat:
  81n

def tail54() -> Nat:
  82n

def tail55() -> Nat:
  83n

def tail56() -> Nat:
  84n

def tail68() -> Nat:
  96n

def tail69() -> Nat:
  97n

def tail70() -> Nat:
  98n

def tail71() -> Nat:
  99n

def tail72() -> Nat:
  100n

def tail73() -> Nat:
  101n

def tail74() -> Nat:
  102n

def tail75() -> Nat:
  103n

def tail106() -> Nat:
  119n

def tail107() -> Nat:
  120n

def tail108() -> Nat:
  121n

def tail109() -> Nat:
  122n

def tail110() -> Nat:
  123n

def tail111() -> Nat:
  124n

def tail112() -> Nat:
  125n

def tail113() -> Nat:
  126n

def tail125() -> Nat:
  138n

def tail126() -> Nat:
  139n

def tail127() -> Nat:
  140n

def tail128() -> Nat:
  141n

def tail129() -> Nat:
  142n

def tail130() -> Nat:
  143n

def tail131() -> Nat:
  144n

def tail_call0() -> Nat:
  12n

def tail_call1() -> Nat:
  2n

def tail_call2() -> Nat:
  5n

def tail_call3() -> Nat:
  4n

def tail_call6() -> Nat:
  9n

def tail_call8() -> Nat:
  13n

def tail_call9() -> Nat:
  14n

def tail_call10() -> Nat:
  15n

def tail_call14() -> Nat:
  16n

def tail_mark0() -> Nat:
  4n

def tail_mark5() -> Nat:
  1n

def tail_mark11() -> Nat:
  10n

def tail_mark12() -> Nat:
  13n

def tail_mark13() -> Nat:
  17n

def tail_code1() -> G.Expr:
  C.body2()

def tail_code2() -> G.Expr:
  C.body5()

def tail_code3() -> G.Expr:
  C.body4()

def tail_code6() -> G.Expr:
  C.body9()

def tail_code8() -> G.Expr:
  C.body13()

def tail_code9() -> G.Expr:
  C.body14()

def tail_code10() -> G.Expr:
  C.body15()

def tail_code14() -> G.Expr:
  C.body16()

def tail_storage() -> G.Expr:
  C.region13(C.fold13())

def tail_relative() -> G.Expr:
  C.region16(C.fold16())

def tail_region(fields: G.Expr) -> G.Expr:
  C.region12(fields)

def tail_loop() -> G.Expr:
  C.fold12()

def tail_gate() -> G.Expr:
  C.gate12()

# The query itself, at the top of the capture. A caller of the query has the
# same code with all slots, call numbers and constants moved.
def at(k: Nat) -> Nat:
  k

def call(k: Nat) -> Nat:
  k

def mark(k: Nat) -> Nat:
  k

def frame_image() -> G.Expr:
  C.body1()

def frame_run() -> G.Expr:
  C.body9()

def frame_root() -> G.Expr:
  C.body5()

def frame_tail() -> G.Expr:
  C.body12()

def frame_width() -> G.Expr:
  C.body15()

def frame_prepare() -> G.Expr:
  C.body7()

def frame_region(a: G.Expr,b: G.Expr,c: G.Expr,d: G.Expr) -> G.Expr:
  C.region0(a,b,c,d)

def frame_gate_a() -> G.Expr:
  C.gate0a()

def frame_gate_b() -> G.Expr:
  C.gate0b()

def frame_gate_c() -> G.Expr:
  C.gate0c()

def frame_gate_d() -> G.Expr:
  C.gate0d()

def frame_step_a() -> G.Expr:
  C.step0a()

def frame_step_b() -> G.Expr:
  C.step0b()

def frame_step_c() -> G.Expr:
  C.step0c()

def frame_step_d() -> G.Expr:
  C.step0d()

def frame_fold_a() -> G.Expr:
  C.fold0a()

def frame_fold_b() -> G.Expr:
  C.fold0b()

def frame_fold_c() -> G.Expr:
  C.fold0c()

def frame_fold_d() -> G.Expr:
  C.fold0d()

def frame_query(plan: S.Schedule,+mode: Nat,+r: S.Value,+j: S.Value,+a: S.Value) -> S.Value:
  M.query0(plan,mode,r,j,a)

def frame_model_image(+r: S.Value,+i: S.Value) -> S.Value:
  M.callee0(r,i)

def frame_model_run(+r: S.Value,+i: S.Value) -> S.Value:
  M.callee1(r,i)

def frame_model_root(+r: S.Value,+i: S.Value) -> S.Value:
  M.callee2(r,i)

def frame_model_tail(+r: S.Value,+i: S.Value) -> S.Value:
  M.callee3(r,i)

def frame_model_width(+r: S.Value,+i: S.Value) -> S.Value:
  M.callee4(r,i)

def frame_model_prepare(+r: S.Value,+i: S.Value) -> S.Value:
  M.callee5(r,i)

# Whether the checked function is the helper that the query calls back.
def helper_checked() -> Bool:
  False{}
