import Base
import ./Contracts.bend as K
import ./Rename.bend as R
import ./Goose.bend as G
import ./Semantics.bend as S
import ./Capture.bend as C
import ./Model.bend as M

# The flat caller uses query 8 in the model and body 2 in the capture.
# The shared proofs check these bindings against the executed trees.

# Size query, field scan, root predicate and setter.
def size() -> G.Expr:
  C.body2()

def size_owner() -> Nat:
  7n

def size_id() -> Nat:
  8n

def size_hit() -> Nat:
  9n

def size_at() -> Nat:
  10n

def size_class() -> Nat:
  11n

def size_cursor() -> Nat:
  12n

def size_row() -> Nat:
  13n

def root_owner() -> Nat:
  17n

def root_id() -> Nat:
  18n

def set_owner() -> Nat:
  21n

def set_id() -> Nat:
  22n

def set_shift() -> Nat:
  23n

def set_value() -> Nat:
  24n

def gate() -> G.Expr:
  C.gate2()

def step() -> G.Expr:
  C.step2()

def fold() -> G.Expr:
  C.fold2()

def root() -> G.Expr:
  C.body3()

def setter() -> G.Expr:
  C.body4()

def region(fields: G.Expr) -> G.Expr:
  C.region2(fields)

def query(plan: S.Schedule, +v0: S.Value, +v1: S.Value, +v2: S.Value) -> S.Value:
  M.query8(plan,v0,v1,v2)

def test(+v0: S.Value, +v1: S.Value, +v2: S.Value) -> S.Value:
  M.test8(v0,v1,v2)

def read(+v0: S.Value, +v1: S.Value, +v2: S.Value) -> S.Value:
  M.read8(v0,v1,v2)

def key(+v0: S.Value, +v1: S.Value, +v2: S.Value, +v3: S.Value) -> S.Value:
  M.key8(v0,v1,v2,v3)

def adjust(+v0: S.Value, +v1: S.Value, +v2: S.Value, +answer: S.Value) -> S.Value:
  M.adjust8(v0,v1,v2,answer)

def start(+v0: S.Value, +v1: S.Value, visit: @+r: S.Value -> @+i: S.Value -> @+a: S.Value -> S.Value) -> S.Value:
  M.start8(v0,v1,visit)

def cached(+v0: S.Value, +v1: S.Value, +v2: S.Value) -> S.Value:
  M.callee0(v0,v1,v2)

def root_index() -> Nat:
  3n

def setter_index() -> Nat:
  4n

# Image query, field scan and direct array edge.
def image_owner() -> Nat:
  44n

def image_id() -> Nat:
  45n

def image_type() -> Nat:
  46n

def image_cursor() -> Nat:
  47n

def image_row() -> Nat:
  48n

def pad_index() -> Nat:
  9n

def image_index() -> Nat:
  8n

def image() -> G.Expr:
  C.body8()

def search(plan: S.Schedule, +v0: S.Value, +v1: S.Value) -> S.Value:
  M.search7(plan,v0,v1)

def begin(+v0: S.Value, +v1: S.Value, child: @+r: S.Value -> @+key: S.Value -> S.Value, scan: @+i: S.Value -> S.Value) -> S.Value:
  M.begin7(v0,v1,child,scan)

# Lexical environment at the two calls inside cc_image_type.
def type_owner() -> Nat:
  35n

def type_id() -> Nat:
  36n

def type_hit() -> Nat:
  37n

def type_kind() -> Nat:
  40n

def type_answer() -> Nat:
  41n

def type_pair() -> Nat:
  43n

def classify() -> G.Expr:
  C.body6()

def model(xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,i: Nat) -> S.Value:
  M.callee2(S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),S.word64(i))

# The storage query uses a separate range of locals, calls and constants.
def storage_names() -> R.Moves:
  R.Moves{R.Slot{0n,52n,R.Slot{1n,53n,R.Slot{2n,2n,R.Slot{3n,3n,R.Slot{4n,4n,R.Slot{5n,54n,R.Slot{6n,55n,R.Slot{7n,56n,R.Slot{8n,57n,R.Slot{9n,58n,R.Slot{10n,59n,R.Slot{11n,60n,R.Slot{12n,61n,R.Slot{13n,62n,R.Slot{14n,63n,R.Slot{15n,64n,R.Slot{16n,65n,R.Slot{17n,66n,R.Slot{18n,67n,R.Slot{19n,68n,R.Slot{20n,21n,R.Slot{21n,22n,R.Slot{22n,23n,R.Slot{23n,24n,R.Slot{24n,25n,R.Slot{25n,26n,R.NoSlots{}}}}}}}}}}}}}}}}}}}}}}}}}}},
    R.Slot{0n,9n,R.Slot{1n,1n,R.Slot{2n,10n,R.Slot{3n,4n,R.Slot{4n,5n,R.NoSlots{}}}}}},
    R.Slot{0n,1n,R.Slot{1n,2n,R.Slot{2n,3n,R.Slot{3n,4n,R.Slot{4n,5n,R.Slot{5n,7n,R.Slot{6n,8n,R.Slot{7n,0n,R.Slot{8n,13n,R.Slot{9n,9n,R.NoSlots{}}}}}}}}}}}}

def storage_back() -> R.Moves:
  R.Moves{R.Slot{2n,2n,R.Slot{3n,3n,R.Slot{4n,4n,R.Slot{21n,20n,R.Slot{22n,21n,R.Slot{23n,22n,R.Slot{24n,23n,R.Slot{25n,24n,R.Slot{26n,25n,R.Slot{52n,0n,R.Slot{53n,1n,R.Slot{54n,5n,R.Slot{55n,6n,R.Slot{56n,7n,R.Slot{57n,8n,R.Slot{58n,9n,R.Slot{59n,10n,R.Slot{60n,11n,R.Slot{61n,12n,R.Slot{62n,13n,R.Slot{63n,14n,R.Slot{64n,15n,R.Slot{65n,16n,R.Slot{66n,17n,R.Slot{67n,18n,R.Slot{68n,19n,R.NoSlots{}}}}}}}}}}}}}}}}}}}}}}}}}}},
    R.Slot{1n,1n,R.Slot{4n,3n,R.Slot{5n,4n,R.Slot{9n,0n,R.Slot{10n,2n,R.NoSlots{}}}}}},
    R.Slot{0n,7n,R.Slot{1n,0n,R.Slot{2n,1n,R.Slot{3n,2n,R.Slot{4n,3n,R.Slot{5n,4n,R.Slot{7n,5n,R.Slot{8n,6n,R.Slot{9n,9n,R.Slot{13n,8n,R.NoSlots{}}}}}}}}}}}}

def storage_get() -> G.Expr:
  R.move(C.body1(),storage_back())

def storage_set() -> G.Expr:
  R.move(C.body10(),storage_back())

def storage_gate() -> G.Expr:
  R.move(C.gate9(),storage_back())

def storage_step() -> G.Expr:
  R.move(C.step9(),storage_back())

def storage_region() -> G.Expr:
  R.move(C.region9(C.fold9()),storage_back())

def storage_rules() -> K.Rules:
  K.CheckCall{1n, G.Binary{S.And{}, G.Binary{S.Lt{}, G.Name{3n}, G.Length{G.Member{2n, 5n}}}, G.Binary{S.Lt{}, G.Name{3n}, G.Power{31n}}},
    K.CheckCall{2n, G.Binary{S.And{}, G.Binary{S.Lt{}, G.Name{17n}, G.Length{G.Member{16n, 5n}}}, G.Binary{S.Lt{}, G.Name{17n}, G.Power{31n}}},
    K.CheckCall{3n, G.Binary{S.And{}, G.Binary{S.Lt{}, G.Name{21n}, G.Length{G.Member{20n, 5n}}}, G.Binary{S.Lt{}, G.Name{21n}, G.Power{31n}}},
    K.CheckCall{4n, G.Binary{S.And{}, G.Binary{S.Lt{}, G.Name{25n}, G.Length{G.Member{24n, 5n}}}, G.Binary{S.Lt{}, G.Name{25n}, G.Power{31n}}}, K.NoChecks{}}}}}

def storage_model(plan: S.Schedule,+r: S.Value,+i: S.Value) -> S.Value:
  M.query13(plan,r,i)

# Both checking modes occur in the shared width library. The caller
# executes the original body. Entry checks are explicit hypotheses.
def checks() -> Bool:
  True{}

def image_model(+p: S.Value,+i: S.Value) -> S.Value:
  M.callee2(p,i)

def region_slot(k: Nat) -> Nat:
  match k:
    case 0n: 71n
    case 1n: 72n
    case 2n: 73n
    case 3n: 35n
    case 4n: 36n
    case 31n: 25n
    case 32n: 26n
    case _: 33n+k

def region_mark(k: Nat) -> Nat:
  match k:
    case 1n: 3n
    case 2n: 6n
    case 3n: 5n
    case 4n: 0n
    case 5n: 7n
    case 8n: 4n
    case _: k

def region_image() -> Nat:
  6n

def region_prepare_index() -> Nat:
  5n

def region_prepare() -> G.Expr:
  C.body5()

def region_structs_gate() -> G.Expr:
  C.gate11a()

def region_structs_step() -> G.Expr:
  C.step11a()

def region_tuples_gate() -> G.Expr:
  C.gate11b()

def region_tuples_step() -> G.Expr:
  C.step11b()

def region_enums_gate() -> G.Expr:
  C.gate11c()

def region_enums_step() -> G.Expr:
  C.step11c()

def region_code() -> G.Expr:
  C.region11(C.fold11a(),C.fold11b(),C.fold11c())

def region_query(plan: S.Schedule,+mode: Nat,+r: S.Value,+i: S.Value,+a: S.Value) -> S.Value:
  M.query5(plan,mode,r,i,a)

def region_test(mode: Nat,+r: S.Value,+i: S.Value,+a: S.Value) -> S.Value:
  M.test5(mode,r,i,a)

# The self query and the guarded scan it selects.

def slot(k: Nat) -> Nat:
  match k:
    case 0n: 96n
    case 1n: 97n
    case 2n: 2n
    case 3n: 3n
    case 4n: 4n
    case 5n: 98n
    case 6n: 99n
    case 7n: 7n
    case 8n: 8n
    case 21n: 21n
    case 22n: 22n
    case 23n: 23n
    case 24n: 24n
    case _: 73n+k

def guarded() -> G.Expr:
  C.body14()

def get_body() -> G.Expr:
  C.body1()

def get_index() -> Nat:
  1n

def size_index() -> Nat:
  2n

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

def self_model(+p: S.Value,+i: S.Value) -> S.Value:
  M.fn713222(p,i)

def ty_struct() -> Nat:
  0n

def ty_int() -> Nat:
  1n

def ty_ref() -> Nat:
  2n

def ty_array() -> Nat:
  3n

def a_var() -> Nat:
  6n

def f_pad() -> Nat:
  9n

def tf_optional() -> Nat:
  15n

def type_u8() -> Nat:
  16n

def ty_bool() -> Nat:
  17n

def run_array() -> Nat:
  3n

def run_grow() -> Nat:
  14n

def run_owner() -> Nat:
  94n

def run_id() -> Nat:
  95n

def run_child() -> Nat:
  14n

def self_index() -> Nat:
  13n

# The relative-fields body uses its own numbering for the storage query.

def relative_names() -> R.Moves:
  R.Moves{R.Slot{0n,142n,R.Slot{1n,143n,R.Slot{2n,144n,R.Slot{3n,145n,R.Slot{4n,2n,R.Slot{5n,3n,R.Slot{6n,4n,R.Slot{7n,146n,R.Slot{8n,147n,R.Slot{9n,148n,R.Slot{10n,149n,R.Slot{11n,150n,R.Slot{12n,38n,R.Slot{13n,39n,R.Slot{14n,151n,R.Slot{15n,152n,R.Slot{16n,153n,R.Slot{17n,154n,R.Slot{18n,155n,R.Slot{19n,65n,R.Slot{20n,66n,R.Slot{21n,67n,R.Slot{22n,68n,R.Slot{23n,21n,R.Slot{24n,22n,R.Slot{25n,23n,R.Slot{26n,24n,R.Slot{27n,25n,R.Slot{28n,26n,R.NoSlots{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}},
    R.Slot{0n,17n,R.Slot{1n,1n,R.Slot{2n,7n,R.Slot{3n,10n,R.Slot{4n,4n,R.Slot{5n,5n,R.NoSlots{}}}}}}},
    R.Slot{0n,2n,R.Slot{1n,3n,R.Slot{2n,4n,R.Slot{3n,5n,R.Slot{4n,0n,R.Slot{5n,7n,R.Slot{6n,13n,R.Slot{7n,9n,R.Slot{8n,12n,R.NoSlots{}}}}}}}}}}}

def relative_back() -> R.Moves:
  R.Moves{R.Slot{2n,4n,R.Slot{3n,5n,R.Slot{4n,6n,R.Slot{21n,23n,R.Slot{22n,24n,R.Slot{23n,25n,R.Slot{24n,26n,R.Slot{25n,27n,R.Slot{26n,28n,R.Slot{38n,12n,R.Slot{39n,13n,R.Slot{65n,19n,R.Slot{66n,20n,R.Slot{67n,21n,R.Slot{68n,22n,R.Slot{142n,0n,R.Slot{143n,1n,R.Slot{144n,2n,R.Slot{145n,3n,R.Slot{146n,7n,R.Slot{147n,8n,R.Slot{148n,9n,R.Slot{149n,10n,R.Slot{150n,11n,R.Slot{151n,14n,R.Slot{152n,15n,R.Slot{153n,16n,R.Slot{154n,17n,R.Slot{155n,18n,R.NoSlots{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}},
    R.Slot{1n,1n,R.Slot{4n,4n,R.Slot{5n,5n,R.Slot{7n,2n,R.Slot{10n,3n,R.Slot{17n,0n,R.NoSlots{}}}}}}},
    R.Slot{0n,4n,R.Slot{2n,0n,R.Slot{3n,1n,R.Slot{4n,2n,R.Slot{5n,3n,R.Slot{7n,5n,R.Slot{9n,7n,R.Slot{12n,8n,R.Slot{13n,6n,R.NoSlots{}}}}}}}}}}}

def relative_get() -> G.Expr:
  R.move(C.body1(),relative_back())

def relative_set() -> G.Expr:
  R.move(C.body10(),relative_back())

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

# The tail scan takes a query depth and a separate list budget.

def tail_level(+c: Nat,+r: S.Value,+i: S.Value,child: @+r: S.Value -> @+i: S.Value -> S.Value) -> S.Value:
  M.level12(c,r,i,child)

def tail_model(depth: Nat,+c: Nat,+r: S.Value,+i: S.Value) -> S.Value:
  M.query12(depth,c,r,i)

def tail_scan(n: Nat,+r: S.Value,+j: S.Value,+i: S.Value) -> S.Value:
  M.scan12(n,r,j,i)

def tail_visit(+r: S.Value,+j: S.Value,+i: S.Value) -> S.Value:
  M.visit12(r,j,i)

def tail0() -> Nat:
  119n

def tail1() -> Nat:
  120n

def tail2() -> Nat:
  2n

def tail3() -> Nat:
  3n

def tail4() -> Nat:
  4n

def tail5() -> Nat:
  121n

def tail6() -> Nat:
  122n

def tail7() -> Nat:
  123n

def tail8() -> Nat:
  17n

def tail9() -> Nat:
  18n

def tail11() -> Nat:
  7n

def tail12() -> Nat:
  8n

def tail28() -> Nat:
  124n

def tail29() -> Nat:
  125n

def tail30() -> Nat:
  126n

def tail31() -> Nat:
  94n

def tail32() -> Nat:
  95n

def tail47() -> Nat:
  127n

def tail48() -> Nat:
  128n

def tail49() -> Nat:
  129n

def tail50() -> Nat:
  130n

def tail51() -> Nat:
  131n

def tail52() -> Nat:
  132n

def tail53() -> Nat:
  133n

def tail54() -> Nat:
  134n

def tail55() -> Nat:
  52n

def tail56() -> Nat:
  53n

def tail68() -> Nat:
  65n

def tail69() -> Nat:
  66n

def tail70() -> Nat:
  67n

def tail71() -> Nat:
  68n

def tail72() -> Nat:
  135n

def tail73() -> Nat:
  136n

def tail74() -> Nat:
  71n

def tail75() -> Nat:
  72n

def tail106() -> Nat:
  137n

def tail107() -> Nat:
  138n

def tail108() -> Nat:
  139n

def tail109() -> Nat:
  140n

def tail110() -> Nat:
  141n

def tail111() -> Nat:
  142n

def tail112() -> Nat:
  143n

def tail113() -> Nat:
  144n

def tail125() -> Nat:
  156n

def tail126() -> Nat:
  157n

def tail127() -> Nat:
  158n

def tail128() -> Nat:
  159n

def tail129() -> Nat:
  160n

def tail130() -> Nat:
  161n

def tail131() -> Nat:
  162n

def tail_call0() -> Nat:
  16n

def tail_call1() -> Nat:
  1n

def tail_call2() -> Nat:
  3n

def tail_call3() -> Nat:
  2n

def tail_call6() -> Nat:
  13n

def tail_call8() -> Nat:
  9n

def tail_call9() -> Nat:
  10n

def tail_call10() -> Nat:
  11n

def tail_call14() -> Nat:
  17n

def tail_mark0() -> Nat:
  0n

def tail_mark5() -> Nat:
  3n

def tail_mark11() -> Nat:
  9n

def tail_mark12() -> Nat:
  14n

def tail_mark13() -> Nat:
  18n

def tail_code1() -> G.Expr:
  C.body1()

def tail_code2() -> G.Expr:
  C.body3()

def tail_code3() -> G.Expr:
  C.body2()

def tail_code6() -> G.Expr:
  C.body13()

def tail_code8() -> G.Expr:
  C.body9()

def tail_code9() -> G.Expr:
  C.body10()

def tail_code10() -> G.Expr:
  C.body11()

def tail_code14() -> G.Expr:
  C.body17()

def tail_storage() -> G.Expr:
  C.region9(C.fold9())

def tail_relative() -> G.Expr:
  C.region17(C.fold17())

def tail_region(fields: G.Expr) -> G.Expr:
  C.region16(fields)

def tail_loop() -> G.Expr:
  C.fold16()

def tail_gate() -> G.Expr:
  C.gate16()

# The last child is the complete frame query. Its body and recursive
# calls share the rank chosen by the outer flat caller.

def at(k: Nat) -> Nat:
  match k:
    case 0n: 90n
    case 1n: 91n
    case 2n: 92n
    case 3n: 35n
    case 4n: 36n
    case 23n: 17n
    case 24n: 18n
    case 31n: 25n
    case 32n: 26n
    case 41n: 93n
    case 42n: 94n
    case 43n: 95n
    case 58n: 110n
    case 59n: 111n
    case 60n: 112n
    case 61n: 113n
    case 62n: 114n
    case 65n: 117n
    case 66n: 118n
    case 67n: 119n
    case 68n: 120n
    case 102n: 71n
    case 103n: 72n
    case _: 18n+k

def call(k: Nat) -> Nat:
  match k:
    case 0n: 12n
    case 1n: 6n
    case 2n: 1n
    case 3n: 7n
    case 4n: 2n
    case 5n: 3n
    case 6n: 4n
    case 7n: 5n
    case 8n: 8n
    case 9n: 13n
    case 10n: 14n
    case 11n: 15n
    case 12n: 16n
    case 13n: 9n
    case 14n: 10n
    case 15n: 11n
    case 16n: 17n
    case _: k

def mark(k: Nat) -> Nat:
  match k:
    case 4n: 0n
    case 5n: 7n
    case 18n: 13n
    case _: k

def frame_image() -> G.Expr:
  C.body6()

def frame_run() -> G.Expr:
  C.body13()

def frame_root() -> G.Expr:
  C.body3()

def frame_tail() -> G.Expr:
  C.body16()

def frame_width() -> G.Expr:
  C.body11()

def frame_prepare() -> G.Expr:
  C.body5()

def frame_region(a: G.Expr,b: G.Expr,c: G.Expr,d: G.Expr) -> G.Expr:
  C.region12(a,b,c,d)

def frame_gate_a() -> G.Expr:
  C.gate12a()

def frame_gate_b() -> G.Expr:
  C.gate12b()

def frame_gate_c() -> G.Expr:
  C.gate12c()

def frame_gate_d() -> G.Expr:
  C.gate12d()

def frame_step_a() -> G.Expr:
  C.step12a()

def frame_step_b() -> G.Expr:
  C.step12b()

def frame_step_c() -> G.Expr:
  C.step12c()

def frame_step_d() -> G.Expr:
  C.step12d()

def frame_fold_a() -> G.Expr:
  C.fold12a()

def frame_fold_b() -> G.Expr:
  C.fold12b()

def frame_fold_c() -> G.Expr:
  C.fold12c()

def frame_fold_d() -> G.Expr:
  C.fold12d()

def frame_query(plan: S.Schedule,+mode: Nat,+r: S.Value,+j: S.Value,+a: S.Value) -> S.Value:
  M.query4(plan,mode,r,j,a)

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

# The caller enters the frame query. Its root-component search is
# the mutually recursive callee.
def helper_checked() -> Bool:
  False{}
