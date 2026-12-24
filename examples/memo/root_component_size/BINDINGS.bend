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
  C.body5()

def size_owner() -> Nat:
  15n

def size_id() -> Nat:
  16n

def size_hit() -> Nat:
  17n

def size_at() -> Nat:
  18n

def size_class() -> Nat:
  19n

def size_cursor() -> Nat:
  20n

def size_row() -> Nat:
  21n

def root_owner() -> Nat:
  25n

def root_id() -> Nat:
  26n

def set_owner() -> Nat:
  29n

def set_id() -> Nat:
  30n

def set_shift() -> Nat:
  31n

def set_value() -> Nat:
  32n

def gate() -> G.Expr:
  C.gate5()

def step() -> G.Expr:
  C.step5()

def fold() -> G.Expr:
  C.fold5()

def root() -> G.Expr:
  C.body6()

def setter() -> G.Expr:
  C.body7()

def region(fields: G.Expr) -> G.Expr:
  C.region5(fields)

def query(plan: S.Schedule, +v0: S.Value, +v1: S.Value, +v2: S.Value) -> S.Value:
  M.query7(plan,v0,v1,v2)

def test(+v0: S.Value, +v1: S.Value, +v2: S.Value) -> S.Value:
  M.test7(v0,v1,v2)

def read(+v0: S.Value, +v1: S.Value, +v2: S.Value) -> S.Value:
  M.read7(v0,v1,v2)

def key(+v0: S.Value, +v1: S.Value, +v2: S.Value, +v3: S.Value) -> S.Value:
  M.key7(v0,v1,v2,v3)

def adjust(+v0: S.Value, +v1: S.Value, +v2: S.Value, +answer: S.Value) -> S.Value:
  M.adjust7(v0,v1,v2,answer)

def start(+v0: S.Value, +v1: S.Value, visit: @+r: S.Value -> @+i: S.Value -> @+a: S.Value -> S.Value) -> S.Value:
  M.start7(v0,v1,visit)

def cached(+v0: S.Value, +v1: S.Value, +v2: S.Value) -> S.Value:
  M.fn712270(v0,v1,v2)

def root_index() -> Nat:
  6n

def setter_index() -> Nat:
  7n

def checks() -> Bool:
  True{}

# The guarded scan nested in cc_self_run.
def slot(k: Nat) -> Nat:
  match k:
    case 0n: 46n
    case 1n: 47n
    case 2n: 7n
    case 3n: 8n
    case 4n: 9n
    case 5n: 48n
    case 6n: 49n
    case 7n: 15n
    case 8n: 16n
    case 21n: 29n
    case 22n: 30n
    case 23n: 31n
    case 24n: 32n
    case _: 23n+k

def guarded() -> G.Expr:
  C.body11()

def get_body() -> G.Expr:
  C.body3()

def get_index() -> Nat:
  3n

def size_index() -> Nat:
  5n

def scan_walk(n: Nat,+p: S.Value,+i: S.Value,+state: S.Value) -> S.Value:
  M.walk16(n,p,i,state)

def scan_done(+p: S.Value,+i: S.Value,+state: S.Value) -> S.Value:
  M.done16(p,i,state)

def scan_move(+p: S.Value,+i: S.Value,+field: S.Value,+link: S.Value,+text: S.Value,+ok: S.Value) -> S.Value:
  M.move16(p,i,field,link,text,ok)

def width(+p: S.Value,+i: S.Value) -> S.Value:
  M.fn712481(p,i)

def guard_model(+p: S.Value,+i: S.Value) -> S.Value:
  M.fn713000(p,i)

# Constant ordinals are determined independently by each capture.
def ty_struct() -> Nat:
  5n

def ty_int() -> Nat:
  0n

def ty_ref() -> Nat:
  7n

def ty_array() -> Nat:
  2n

def a_var() -> Nat:
  3n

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
  37n

def image_id() -> Nat:
  38n

def image_type() -> Nat:
  39n

def image_cursor() -> Nat:
  40n

def image_row() -> Nat:
  41n

def pad_index() -> Nat:
  10n

def image_index() -> Nat:
  9n

def image() -> G.Expr:
  C.body9()

def search(plan: S.Schedule, +v0: S.Value, +v1: S.Value) -> S.Value:
  M.search6(plan,v0,v1)

def begin(+v0: S.Value, +v1: S.Value, child: @+r: S.Value -> @+key: S.Value -> S.Value, scan: @+i: S.Value -> S.Value) -> S.Value:
  M.begin6(v0,v1,child,scan)

# Lexical environment at the two calls inside cc_image_type.
def type_owner() -> Nat:
  5n

def type_id() -> Nat:
  6n

def type_hit() -> Nat:
  10n

def type_kind() -> Nat:
  13n

def type_answer() -> Nat:
  14n

def type_pair() -> Nat:
  36n

def classify() -> G.Expr:
  C.body2()

def model(xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,i: Nat) -> S.Value:
  M.fn712726(S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),S.word64(i))

# Raw calls receive an already evaluated word.
def self_model(+p: S.Value,+i: S.Value) -> S.Value:
  M.fn713222(p,i)

def image_model(+p: S.Value,+i: S.Value) -> S.Value:
  M.fn712726(p,i)

# The cc_self_run frame around the guarded scan.
def run_owner() -> Nat:
  44n

def run_id() -> Nat:
  45n

def run_array() -> Nat:
  2n

def run_grow() -> Nat:
  13n

def run_child() -> Nat:
  11n

def self_index() -> Nat:
  10n

# The width query keeps its numbering in this function. Its shared proofs
# ask for each slot, constant and callee.
def region_slot(k: Nat) -> Nat:
  match k:
    case 0n: 104n
    case 1n: 105n
    case 2n: 106n
    case 3n: 5n
    case 4n: 6n
    case 31n: 33n
    case 32n: 34n
    case _: 66n+k

def region_mark(k: Nat) -> Nat:
  match k:
    case 1n: 2n
    case 2n: 3n
    case 3n: 4n
    case 4n: 5n
    case 5n: 6n
    case 8n: 8n
    case 13n: 18n
    case _: k

def region_image() -> Nat:
  2n

def region_prepare_index() -> Nat:
  8n

def region_prepare() -> G.Expr:
  C.body8()

def region_structs_gate() -> G.Expr:
  C.gate16a()

def region_structs_step() -> G.Expr:
  C.step16a()

def region_tuples_gate() -> G.Expr:
  C.gate16b()

def region_tuples_step() -> G.Expr:
  C.step16b()

def region_enums_gate() -> G.Expr:
  C.gate16c()

def region_enums_step() -> G.Expr:
  C.step16c()

def region_code() -> G.Expr:
  C.region16(C.fold16a(),C.fold16b(),C.fold16c())

def region_query(plan: S.Schedule,+mode: Nat,+r: S.Value,+i: S.Value,+a: S.Value) -> S.Value:
  M.query3(plan,mode,r,i,a)

def region_test(mode: Nat,+r: S.Value,+i: S.Value,+a: S.Value) -> S.Value:
  M.test3(mode,r,i,a)

# The storage and relative queries are proved with the numbering of their
# own captures. These maps lead from there to this capture and back.
def storage_names() -> R.Moves:
  R.Moves{R.Slot{0n,85n,R.Slot{1n,86n,R.Slot{2n,7n,R.Slot{3n,8n,R.Slot{4n,9n,R.Slot{5n,87n,R.Slot{6n,88n,R.Slot{7n,89n,R.Slot{8n,90n,R.Slot{9n,91n,R.Slot{10n,92n,R.Slot{11n,93n,R.Slot{12n,94n,R.Slot{13n,95n,R.Slot{14n,96n,R.Slot{15n,97n,R.Slot{16n,98n,R.Slot{17n,99n,R.Slot{18n,100n,R.Slot{19n,101n,R.Slot{20n,29n,R.Slot{21n,30n,R.Slot{22n,31n,R.Slot{23n,32n,R.Slot{24n,33n,R.Slot{25n,34n,R.NoSlots{}}}}}}}}}}}}}}}}}}}}}}}}}}},
    R.Slot{0n,14n,R.Slot{1n,3n,R.Slot{2n,15n,R.Slot{3n,7n,R.Slot{4n,8n,R.NoSlots{}}}}}},
    R.Slot{0n,0n,R.Slot{1n,7n,R.Slot{2n,2n,R.Slot{3n,8n,R.Slot{4n,4n,R.Slot{5n,6n,R.Slot{6n,9n,R.Slot{7n,5n,R.Slot{8n,18n,R.Slot{9n,10n,R.NoSlots{}}}}}}}}}}}}

def storage_back() -> R.Moves:
  R.Moves{R.Slot{7n,2n,R.Slot{8n,3n,R.Slot{9n,4n,R.Slot{29n,20n,R.Slot{30n,21n,R.Slot{31n,22n,R.Slot{32n,23n,R.Slot{33n,24n,R.Slot{34n,25n,R.Slot{85n,0n,R.Slot{86n,1n,R.Slot{87n,5n,R.Slot{88n,6n,R.Slot{89n,7n,R.Slot{90n,8n,R.Slot{91n,9n,R.Slot{92n,10n,R.Slot{93n,11n,R.Slot{94n,12n,R.Slot{95n,13n,R.Slot{96n,14n,R.Slot{97n,15n,R.Slot{98n,16n,R.Slot{99n,17n,R.Slot{100n,18n,R.Slot{101n,19n,R.NoSlots{}}}}}}}}}}}}}}}}}}}}}}}}}}},
    R.Slot{3n,1n,R.Slot{7n,3n,R.Slot{8n,4n,R.Slot{14n,0n,R.Slot{15n,2n,R.NoSlots{}}}}}},
    R.Slot{5n,7n,R.Slot{0n,0n,R.Slot{7n,1n,R.Slot{2n,2n,R.Slot{8n,3n,R.Slot{4n,4n,R.Slot{6n,5n,R.Slot{9n,6n,R.Slot{10n,9n,R.Slot{18n,8n,R.NoSlots{}}}}}}}}}}}}

def storage_get() -> G.Expr:
  R.move(C.body3(),storage_back())

def storage_set() -> G.Expr:
  R.move(C.body15(),storage_back())

def storage_gate() -> G.Expr:
  R.move(C.gate14(),storage_back())

def storage_step() -> G.Expr:
  R.move(C.step14(),storage_back())

def storage_region() -> G.Expr:
  R.move(C.region14(C.fold14()),storage_back())

def storage_rules() -> K.Rules:
  K.CheckCall{1n, G.Binary{S.And{}, G.Binary{S.Lt{}, G.Name{3n}, G.Length{G.Member{2n, 5n}}}, G.Binary{S.Lt{}, G.Name{3n}, G.Power{31n}}}, 
    K.CheckCall{2n, G.Binary{S.And{}, G.Binary{S.Lt{}, G.Name{17n}, G.Length{G.Member{16n, 5n}}}, G.Binary{S.Lt{}, G.Name{17n}, G.Power{31n}}}, 
    K.CheckCall{3n, G.Binary{S.And{}, G.Binary{S.Lt{}, G.Name{21n}, G.Length{G.Member{20n, 5n}}}, G.Binary{S.Lt{}, G.Name{21n}, G.Power{31n}}}, 
    K.CheckCall{4n, G.Binary{S.And{}, G.Binary{S.Lt{}, G.Name{25n}, G.Length{G.Member{24n, 5n}}}, G.Binary{S.Lt{}, G.Name{25n}, G.Power{31n}}}, K.NoChecks{}}}}}

def storage_model(plan: S.Schedule,+r: S.Value,+i: S.Value) -> S.Value:
  M.query12(plan,r,i)

def relative_names() -> R.Moves:
  R.Moves{R.Slot{0n,126n,R.Slot{1n,127n,R.Slot{2n,128n,R.Slot{3n,129n,R.Slot{4n,7n,R.Slot{5n,8n,R.Slot{6n,9n,R.Slot{7n,130n,R.Slot{8n,131n,R.Slot{9n,132n,R.Slot{10n,133n,R.Slot{11n,134n,R.Slot{12n,11n,R.Slot{13n,12n,R.Slot{14n,135n,R.Slot{15n,136n,R.Slot{16n,137n,R.Slot{17n,138n,R.Slot{18n,139n,R.Slot{19n,98n,R.Slot{20n,99n,R.Slot{21n,100n,R.Slot{22n,101n,R.Slot{23n,29n,R.Slot{24n,30n,R.Slot{25n,31n,R.Slot{26n,32n,R.Slot{27n,33n,R.Slot{28n,34n,R.NoSlots{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}},
    R.Slot{0n,17n,R.Slot{1n,3n,R.Slot{2n,4n,R.Slot{3n,15n,R.Slot{4n,7n,R.Slot{5n,8n,R.NoSlots{}}}}}}},
    R.Slot{0n,7n,R.Slot{1n,2n,R.Slot{2n,8n,R.Slot{3n,4n,R.Slot{4n,5n,R.Slot{5n,6n,R.Slot{6n,18n,R.Slot{7n,10n,R.Slot{8n,1n,R.NoSlots{}}}}}}}}}}}

def relative_back() -> R.Moves:
  R.Moves{R.Slot{7n,4n,R.Slot{8n,5n,R.Slot{9n,6n,R.Slot{29n,23n,R.Slot{30n,24n,R.Slot{31n,25n,R.Slot{32n,26n,R.Slot{33n,27n,R.Slot{34n,28n,R.Slot{98n,19n,R.Slot{99n,20n,R.Slot{100n,21n,R.Slot{101n,22n,R.Slot{11n,12n,R.Slot{12n,13n,R.Slot{126n,0n,R.Slot{127n,1n,R.Slot{128n,2n,R.Slot{129n,3n,R.Slot{130n,7n,R.Slot{131n,8n,R.Slot{132n,9n,R.Slot{133n,10n,R.Slot{134n,11n,R.Slot{135n,14n,R.Slot{136n,15n,R.Slot{137n,16n,R.Slot{138n,17n,R.Slot{139n,18n,R.NoSlots{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}},
    R.Slot{3n,1n,R.Slot{7n,4n,R.Slot{8n,5n,R.Slot{15n,3n,R.Slot{4n,2n,R.Slot{17n,0n,R.NoSlots{}}}}}}},
    R.Slot{5n,4n,R.Slot{7n,0n,R.Slot{2n,1n,R.Slot{8n,2n,R.Slot{4n,3n,R.Slot{6n,5n,R.Slot{10n,7n,R.Slot{18n,6n,R.Slot{1n,8n,R.NoSlots{}}}}}}}}}}}

def relative_get() -> G.Expr:
  R.move(C.body3(),relative_back())

def relative_set() -> G.Expr:
  R.move(C.body15(),relative_back())

def relative_gate() -> G.Expr:
  R.move(C.gate17(),relative_back())

def relative_step() -> G.Expr:
  R.move(C.step17(),relative_back())

def relative_region() -> G.Expr:
  R.move(C.region17(C.fold17()),relative_back())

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
  M.query14(plan,r,i,own,t)

# The tail query of the model.
def tail_level(+c: Nat,+r: S.Value,+i: S.Value,child: @+r: S.Value -> @+i: S.Value -> S.Value) -> S.Value:
  M.level11(c,r,i,child)

def tail_model(depth: Nat,+c: Nat,+r: S.Value,+i: S.Value) -> S.Value:
  M.query11(depth,c,r,i)

def tail_scan(n: Nat,+r: S.Value,+j: S.Value,+i: S.Value) -> S.Value:
  M.scan11(n,r,j,i)

def tail_visit(+r: S.Value,+j: S.Value,+i: S.Value) -> S.Value:
  M.visit11(r,j,i)

# The tail search, named by the numbers of its own capture. A caller
# gives the same names to the slots of its nested call.
def tail0() -> Nat:
  69n

def tail1() -> Nat:
  70n

def tail2() -> Nat:
  7n

def tail3() -> Nat:
  8n

def tail4() -> Nat:
  9n

def tail5() -> Nat:
  71n

def tail6() -> Nat:
  72n

def tail7() -> Nat:
  73n

def tail8() -> Nat:
  25n

def tail9() -> Nat:
  26n

def tail11() -> Nat:
  15n

def tail12() -> Nat:
  16n

def tail28() -> Nat:
  74n

def tail29() -> Nat:
  75n

def tail30() -> Nat:
  76n

def tail31() -> Nat:
  44n

def tail32() -> Nat:
  45n

def tail47() -> Nat:
  77n

def tail48() -> Nat:
  78n

def tail49() -> Nat:
  79n

def tail50() -> Nat:
  80n

def tail51() -> Nat:
  81n

def tail52() -> Nat:
  82n

def tail53() -> Nat:
  83n

def tail54() -> Nat:
  84n

def tail55() -> Nat:
  85n

def tail56() -> Nat:
  86n

def tail68() -> Nat:
  98n

def tail69() -> Nat:
  99n

def tail70() -> Nat:
  100n

def tail71() -> Nat:
  101n

def tail72() -> Nat:
  102n

def tail73() -> Nat:
  103n

def tail74() -> Nat:
  104n

def tail75() -> Nat:
  105n

def tail106() -> Nat:
  121n

def tail107() -> Nat:
  122n

def tail108() -> Nat:
  123n

def tail109() -> Nat:
  124n

def tail110() -> Nat:
  125n

def tail111() -> Nat:
  126n

def tail112() -> Nat:
  127n

def tail113() -> Nat:
  128n

def tail125() -> Nat:
  140n

def tail126() -> Nat:
  141n

def tail127() -> Nat:
  142n

def tail128() -> Nat:
  143n

def tail129() -> Nat:
  144n

def tail130() -> Nat:
  145n

def tail131() -> Nat:
  146n

def tail_call0() -> Nat:
  13n

def tail_call1() -> Nat:
  3n

def tail_call2() -> Nat:
  6n

def tail_call3() -> Nat:
  5n

def tail_call6() -> Nat:
  10n

def tail_call8() -> Nat:
  14n

def tail_call9() -> Nat:
  15n

def tail_call10() -> Nat:
  16n

def tail_call14() -> Nat:
  17n

def tail_mark0() -> Nat:
  5n

def tail_mark5() -> Nat:
  2n

def tail_mark11() -> Nat:
  10n

def tail_mark12() -> Nat:
  13n

def tail_mark13() -> Nat:
  17n

def tail_code1() -> G.Expr:
  C.body3()

def tail_code2() -> G.Expr:
  C.body6()

def tail_code3() -> G.Expr:
  C.body5()

def tail_code6() -> G.Expr:
  C.body10()

def tail_code8() -> G.Expr:
  C.body14()

def tail_code9() -> G.Expr:
  C.body15()

def tail_code10() -> G.Expr:
  C.body16()

def tail_code14() -> G.Expr:
  C.body17()

def tail_storage() -> G.Expr:
  C.region14(C.fold14())

def tail_relative() -> G.Expr:
  C.region17(C.fold17())

def tail_region(fields: G.Expr) -> G.Expr:
  C.region13(fields)

def tail_loop() -> G.Expr:
  C.fold13()

def tail_gate() -> G.Expr:
  C.gate13()

# The query below its caller. All slots, call numbers and constants of
# cc_frame_size are moved.
def at(k: Nat) -> Nat:
  2n+k

def call(k: Nat) -> Nat:
  1n+k

def mark(k: Nat) -> Nat:
  match k:
    case 0n: 1n
    case 1n: 2n
    case 2n: 3n
    case 3n: 4n
    case 4n: 5n
    case 5n: 6n
    case 6n: 0n
    case _: k

def frame_image() -> G.Expr:
  C.body2()

def frame_run() -> G.Expr:
  C.body10()

def frame_root() -> G.Expr:
  C.body6()

def frame_tail() -> G.Expr:
  C.body13()

def frame_width() -> G.Expr:
  C.body16()

def frame_prepare() -> G.Expr:
  C.body8()

def frame_region(a: G.Expr,b: G.Expr,c: G.Expr,d: G.Expr) -> G.Expr:
  C.region1(a,b,c,d)

def frame_gate_a() -> G.Expr:
  C.gate1a()

def frame_gate_b() -> G.Expr:
  C.gate1b()

def frame_gate_c() -> G.Expr:
  C.gate1c()

def frame_gate_d() -> G.Expr:
  C.gate1d()

def frame_step_a() -> G.Expr:
  C.step1a()

def frame_step_b() -> G.Expr:
  C.step1b()

def frame_step_c() -> G.Expr:
  C.step1c()

def frame_step_d() -> G.Expr:
  C.step1d()

def frame_fold_a() -> G.Expr:
  C.fold1a()

def frame_fold_b() -> G.Expr:
  C.fold1b()

def frame_fold_c() -> G.Expr:
  C.fold1c()

def frame_fold_d() -> G.Expr:
  C.fold1d()

def frame_query(plan: S.Schedule,+mode: Nat,+r: S.Value,+j: S.Value,+a: S.Value) -> S.Value:
  M.query1(plan,mode,r,j,a)

def frame_model_image(+r: S.Value,+i: S.Value) -> S.Value:
  M.fn712726(r,i)

def frame_model_run(+r: S.Value,+i: S.Value) -> S.Value:
  M.fn713222(r,i)

def frame_model_root(+r: S.Value,+i: S.Value) -> S.Value:
  M.fn21026(r,i)

def frame_model_tail(+r: S.Value,+i: S.Value) -> S.Value:
  M.fn717502(r,i)

def frame_model_width(+r: S.Value,+i: S.Value) -> S.Value:
  M.fn714427(r,i)

def frame_model_prepare(+r: S.Value,+i: S.Value) -> S.Value:
  M.fn712235(r,i)

# Whether the checked function is the helper that the query calls back.
def helper_checked() -> Bool:
  True{}
