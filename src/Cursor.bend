import Base
import ./Signed.bend as Z

# The suffix contains token kinds from the current cursor up to the
# exclusive end. The final row is retained even when it is invalid.
type Position is Data:
  At{index: Nat, kind: Nat}

type Outcome is Data:
  Answer{accepted: Bool, half: Bool, cursor: Position}

def seek(+bad: Nat, rows: List<&2,Nat>, +i: Nat) -> Position:
  match rows:
    case Nil{}: At{i,0n}
    case k <> Nil{}: At{i,k}
    case +k <> h <> tail:
      Bool.pick(Position,Nat.is_eq(k,bad),seek(bad,h <> tail,1n+i),At{i,k})

def advance(+bad: Nat, i: Nat, rows: List<&2,Nat>) -> Position:
  match rows:
    case Nil{}: At{i,0n}
    case k <> Nil{}: At{i,k}
    case _ <> k <> tail: seek(bad,k <> tail,1n+i)

# Machine loop. The kind register has already been loaded. The cursor
# is published only on exit. Every back edge consumes one more row.
def scan(+bad: Nat, tail: List<&2,Nat>, +i: Nat, +reg: Nat) -> Position:
  match tail:
    case Nil{}: At{i,reg}
    case k <> rest:
      Bool.pick(Position,Nat.is_eq(reg,bad),scan(bad,rest,1n+i,k),At{i,reg})

def refresh(+bad: Nat, i: Nat, rows: List<&2,Nat>) -> Position:
  match rows:
    case Nil{}: At{i,0n}
    case k <> rest: scan(bad,rest,i,k)

def next(+bad: Nat, +i: Nat, rows: List<&2,Nat>) -> Position:
  match rows:
    case Nil{}: refresh(bad,i,[])
    case k <> Nil{}: refresh(bad,i,[k])
    case _ <> +k <> rest:
      Bool.pick(Position,Nat.is_eq(k,bad),refresh(bad,1n+i,k <> rest),At{1n+i,k})

def loop(+bad: Nat, +rest: List<&2,Nat>, +i: Nat, +k: Nat) ->
  {scan(bad,rest,i,k) == seek(bad,k <> rest,i) : Position}:
  match rest:
    case Nil{}: {==}
    case +h <> +tail:
      %loop(bad,tail,1n+i,h) :
        {scan(bad,h <> tail,i,k) == Bool.pick(Position,Nat.is_eq(k,bad),_,At{i,k}) : Position}
      {==}

def shortcut(+test: Bool, +here: Position, +more: Position) ->
  {Bool.pick(Position,test,Bool.pick(Position,test,more,here),here) ==
   Bool.pick(Position,test,more,here) : Position}:
  match test:
    case False{}: {==}
    case True{}: {==}

def single(+test: Bool, +here: Position) ->
  {Bool.pick(Position,test,here,here) == here : Position}:
  match test:
    case False{}: {==}
    case True{}: {==}

def moves(+bad: Nat, +i: Nat, +rows: List<&2,Nat>) ->
  {next(bad,i,rows) == advance(bad,i,rows) : Position}:
  match rows:
    case Nil{}: {==}
    case _ <> Nil{}: {==}
    case _ <> +k <> Nil{}: single(Nat.is_eq(k,bad),At{1n+i,k})
    case _ <> +k <> +h <> +tail:
      +b = Nat.is_eq(k,bad)
      +at : Position = At{1n+i,k}
      %Equal.sym(Position,scan(bad,h <> tail,1n+i,k),seek(bad,k <> h <> tail,1n+i),
        loop(bad,h <> tail,1n+i,k)) :
        {Bool.pick(Position,b,_,at) == seek(bad,k <> h <> tail,1n+i) : Position}
      shortcut(b,at,seek(bad,h <> tail,2n+i))

def matches(kind: Nat, wanted: Z.Signed) -> Bool:
  match wanted:
    case Z.Negative{_}: False{}
    case Z.Nonnegative{v}: Nat.is_eq(kind,v)

def choice(+gt: Nat, +kind: Nat, +half: Bool, wanted: Z.Signed) -> Bool:
  matches(Bool.pick(Nat,half,gt,kind),wanted)

def accept(+gt: Nat, +bad: Nat, +half: Bool, +kind: Nat, +i: Nat, wanted: Z.Signed,
           rows: List<&2,Nat>) -> Outcome:
  Bool.pick(Outcome,choice(gt,kind,half,wanted),Answer{True{},False{},next(bad,i,rows)},Answer{False{},half,At{i,kind}})

def Contract(+gt: Nat, +bad: Nat) -> Type:
  @+half:Bool -> @+kind:Nat -> @+i:Nat -> @+wanted:Z.Signed -> @+rows:List<&2,Nat> ->
    {accept(gt,bad,half,kind,i,wanted,rows) ==
     Bool.pick(Outcome,choice(gt,kind,half,wanted),Answer{True{},False{},advance(bad,i,rows)},
       Answer{False{},half,At{i,kind}}) : Outcome}

def checked(+gt: Nat, +bad: Nat) -> Contract(gt,bad):
  +half => +kind => +i => +wanted => +rows =>
    %moves(bad,i,rows) :
      {accept(gt,bad,half,kind,i,wanted,rows) ==
       Bool.pick(Outcome,choice(gt,kind,half,wanted),Answer{True{},False{},_},
         Answer{False{},half,At{i,kind}}) : Outcome}
    {==}
