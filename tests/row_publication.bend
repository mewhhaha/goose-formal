import Base
import ./Semantics.bend as S
import ./Wasm.bend as W

# The same node append site can reserve either two or three rows.
# No caller may publish more than its capacity, or expose a partial row.
def observe(n: Nat,reserved: Nat,cap: Nat,pos: Nat,rows: List<&2,List<&2,S.Cell>>,partial: List<&2,S.Cell>,copy: Bool) -> S.Value:
  +schema : W.Slot = W.Column{0n,0n,W.Word{},W.Unknown{}}
  image : W.Slot = W.Building{8n,reserved,schema,schema,[[9n]],partial,copy,rows}
  area : W.Workspace = W.Area{0n,W.BaseLocals{},image}
  state : W.State = W.Writing{W.Saved{},Nil{},Nil{},n,pos,cap,area}
  W.observe(W.Run{W.BaseLocals{},W.Push{W.Long{1n},W.EmptyStack{}},state})

def first() -> List<&2,List<&2,S.Cell>>:
  [[S.Scalar{11n}]]

def second() -> List<&2,List<&2,S.Cell>>:
  [[S.Scalar{11n}],[S.Scalar{24n}]]

def answer() -> S.Value:
  S.Good{S.Pair{S.Word{1n},S.Table{[[9n],[11n]]}}}

def complete() -> {observe(2n,2n,16n,16n,second(),Nil{},False{}) ==
                   S.Good{S.Pair{S.Word{1n},S.Table{[[9n],[11n],[24n]]}}} : S.Value}:
  {==}

def one_of_two() -> {observe(1n,2n,16n,8n,first(),Nil{},False{}) == answer() : S.Value}:
  {==}

def one_of_three() -> {observe(1n,3n,24n,8n,first(),Nil{},False{}) == answer() : S.Value}:
  {==}

def excessive() -> {observe(2n,1n,8n,16n,second(),Nil{},False{}) == S.Fault{} : S.Value}:
  {==}

def skipped() -> {observe(0n,2n,16n,0n,Nil{},Nil{},False{}) == S.Fault{} : S.Value}:
  {==}

def extra() -> {observe(1n,2n,16n,8n,second(),Nil{},False{}) == S.Fault{} : S.Value}:
  {==}

def missing() -> {observe(2n,2n,16n,16n,first(),Nil{},False{}) == S.Fault{} : S.Value}:
  {==}

def dirty() -> {observe(1n,2n,16n,8n,first(),[S.Scalar{24n}],False{}) == S.Fault{} : S.Value}:
  {==}

def unpublished() -> {observe(1n,2n,16n,8n,first(),Nil{},True{}) == S.Fault{} : S.Value}:
  {==}

def wrong_cursor() -> {observe(1n,2n,16n,16n,first(),Nil{},False{}) == S.Fault{} : S.Value}:
  {==}

def wrong_capacity() -> {observe(1n,2n,8n,8n,first(),Nil{},False{}) == S.Fault{} : S.Value}:
  {==}
