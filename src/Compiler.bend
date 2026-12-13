import Base

# Independent table for the primitive type IDs in selfhost/model.goose.
type Primitive is Data:
  Signed{width: Nat}
  Unsigned{width: Nat}
  Float{width: Nat}
  Other{}

def primitive(id: Nat) -> Primitive:
  match id:
    case 2n:
      Signed{8n}
    case 3n:
      Signed{16n}
    case 4n:
      Signed{32n}
    case 5n:
      Signed{64n}
    case 6n:
      Unsigned{8n}
    case 7n:
      Unsigned{16n}
    case 8n:
      Unsigned{32n}
    case 9n:
      Unsigned{64n}
    case 10n:
      Float{32n}
    case 11n:
      Float{64n}
    case _:
      Other{}

def integer(t: Primitive) -> Bool:
  match t:
    case Signed{w}:
      True{}
    case Unsigned{w}:
      True{}
    case _:
      False{}

def unsigned(t: Primitive) -> Bool:
  match t:
    case Unsigned{w}:
      True{}
    case _:
      False{}

def floating(t: Primitive) -> Bool:
  match t:
    case Float{w}:
      True{}
    case _:
      False{}

def numeric(t: Primitive) -> Bool:
  match t:
    case Other{}:
      False{}
    case _:
      True{}

# The integer-width query falls back to 64 outside its intended domain.
def bits(t: Primitive) -> Nat:
  match t:
    case Signed{w}:
      w
    case Unsigned{w}:
      w
    case _:
      64n

law partition:
  for +t: Primitive
  {numeric(t) == Bool.or(integer(t), floating(t)) : Bool}

def partition(t):
  match t:
    case Signed{w}:
      {==}
    case Unsigned{w}:
      {==}
    case Float{w}:
      {==}
    case Other{}:
      {==}

# Syntax shared by the parser and the assignment code generator.
# ++ and -- have an arithmetic operation but are separate statements.
type Update is Data:
  Set{}
  Compound{op: Nat}
  Step{op: Nat}
  Unrelated{}

def update(token: Nat) -> Update:
  match token:
    case 18n:
      Set{}
    case 26n:
      Compound{21n}
    case 27n:
      Compound{22n}
    case 28n:
      Compound{23n}
    case 29n:
      Compound{24n}
    case 30n:
      Compound{25n}
    case 31n:
      Compound{49n}
    case 32n:
      Compound{50n}
    case 33n:
      Compound{51n}
    case 34n:
      Step{21n}
    case 35n:
      Step{22n}
    case 36n:
      Set{}
    case 45n:
      Compound{43n}
    case 46n:
      Compound{44n}
    case _:
      Unrelated{}

def assignment(t: Update) -> Bool:
  match t:
    case Set{}:
      True{}
    case Compound{op}:
      True{}
    case _:
      False{}

def operation(t: Update, token: Nat) -> Nat:
  match t:
    case Compound{op}:
      op
    case Step{op}:
      op
    case _:
      token
