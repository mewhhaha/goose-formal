import Base
import ./Wasm.bend as W
import ./CodeJoin.bend as J
import ./Target.bend as T

# Select straight-line code from the actual checked quote. Immediate
# children count as one instruction. Only explicit block/loop selection
# descends into a child, and a call always retains its linked callee.
def drop(n: Nat,p: J.Prefix) -> J.Prefix:
  match n p:
    case 0n rest: rest
    case 1n+i J.MorePrefix{op,rest}: drop(i,rest)
    case _ J.DonePrefix{}: J.DonePrefix{}

def take(n: Nat,p: J.Prefix) -> J.Prefix:
  match n p:
    case 0n _: J.DonePrefix{}
    case 1n+i J.MorePrefix{op,rest}: J.MorePrefix{op,take(i,rest)}
    case _ J.DonePrefix{}: J.DonePrefix{}

def select(c: W.Code,at: Nat,n: Nat) -> W.Code:
  J.emit(take(n,drop(at,J.prefix(c))),W.End{})

def nested(loop: Bool,p: J.Prefix) -> W.Code:
  match loop p:
    case False{} J.MorePrefix{J.EnterBlock{body},tail}: body
    case True{} J.MorePrefix{J.EnterLoop{body},tail}: body
    case _ _: W.End{}

def block(c: W.Code,at: Nat) -> W.Code:
  nested(False{},drop(at,J.prefix(c)))

def loop(c: W.Code,at: Nat) -> W.Code:
  nested(True{},drop(at,J.prefix(c)))

def body() -> W.Code: block(T.code(),31n)

# The repeated initializers occupy bytes [205,640).
def bases() -> W.Code: select(T.code(),19n,12n)
def checks() -> W.Code: select(body(),0n,15n)
def clear_a() -> W.Code: select(body(),15n,25n)
def initialize() -> W.Code: loop(block(body(),40n),0n)
def snapshot() -> W.Code: select(body(),41n,8n)
def clear_b() -> W.Code: select(body(),49n,25n)
def clear_c() -> W.Code: select(body(),83n,25n)
def phase() -> W.Code: select(body(),117n,27n)
def restore() -> W.Code: select(T.code(),32n,5n)

# Each loop has a header, an inner block with its assignments, and
# the increment and backedge. Keep those different scopes explicit.
def seed_loop() -> W.Code: loop(block(body(),123n),0n)
def seed() -> W.Code: block(seed_loop(),6n)
def outer_loop() -> W.Code: loop(block(body(),130n),20n)
def outer() -> W.Code: block(outer_loop(),6n)
def inner_loop() -> W.Code: loop(block(outer(),46n),0n)
def inner() -> W.Code: block(inner_loop(),6n)
def transpose() -> W.Code: block(inner(),47n)
def copy_loop() -> W.Code: loop(block(outer(),54n),0n)
def rotate() -> W.Code: block(copy_loop(),6n)

def first_byte() -> W.Code: select(outer(),30n,1n)
def prior_byte() -> W.Code: select(block(outer(),39n),21n,1n)
def next_byte() -> W.Code: select(inner(),17n,1n)
def older_byte() -> W.Code: select(transpose(),26n,1n)

def preamble() -> W.Code: select(outer(),0n,11n)
def cost() -> W.Code: select(inner(),22n,3n)
def up() -> W.Code: select(inner(),25n,20n)
def left() -> W.Code: select(inner(),45n,1n)
def diagonal() -> W.Code: select(inner(),46n,1n)
def swapped() -> W.Code: select(transpose(),34n,1n)
def save() -> W.Code: select(inner(),48n,16n)
def minimum() -> W.Code: select(inner(),64n,1n)
def cutoff() -> W.Code: select(outer(),47n,1n)
def answer() -> W.Code: select(body(),131n,13n)
