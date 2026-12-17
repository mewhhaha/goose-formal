import Base
import ./Semantics.bend as S
import ./Signed.bend as Z

# Only the pre-tested traversal can start at a sentinel without
# dereferencing it. Work with arbitrary negative i64 bit patterns.
def empty(+i: Nat, sign: {Cmp.is_lt(Z.compare(i,0n)) == True{} : Bool}) ->
  {S.check_path(S.word(i),S.table([]),0n,True{},S.Always{}) == S.bit(True{}) : S.Value}:
  %Equal.sym(Bool,Cmp.is_lt(Z.compare(i,0n)),True{},sign) :
    {S.bit(Bool.or(_,Bool.and(Nat.is_lt(i,0n),False{}))) == S.bit(True{}) : S.Value}
  {==}

def endpoint(+i: Nat, sign: {Cmp.is_lt(Z.compare(i,0n)) == True{} : Bool}) ->
  {S.path_end(S.word(i),S.table([]),0n,True{},S.Always{}) == S.word(i) : S.Value}:
  %Equal.sym(Bool,Cmp.is_lt(Z.compare(i,0n)),True{},sign) :
    {Bool.pick(S.Value,_,S.word(i),S.within(Nat.is_lt(i,0n),S.Fault{})) == S.word(i) : S.Value}
  {==}

def post_test(+i: Nat) ->
  {S.check_path(S.word(i),S.table([]),0n,True{},S.WhileLink32{0n}) == S.bit(False{}) : S.Value}:
  match i:
    case 0n: {==}
    case 1n+n: {==}

def missing() ->
  {S.path_end(S.word(0n),S.table([[1n]]),0n,True{},S.Always{}) == S.Fault{} : S.Value}:
  {==}

def cycle() ->
  {S.check_path(S.word(0n),S.table([[1n],[0n]]),0n,True{},S.Always{}) == S.bit(False{}) : S.Value}:
  {==}

def exhausted() ->
  {S.path_end(S.word(0n),S.table([[1n],[0n]]),0n,True{},S.Always{}) == S.Fault{} : S.Value}:
  {==}
