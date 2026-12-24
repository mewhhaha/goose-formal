import Base
import ./LAWS.bend as L
import ./Model.bend as M
import ./Capture.bend as C
import ./Goose.bend as G
import ./Safety.bend as Safety
import ./Semantics.bend as S

def L.hide(bindings,token,type_name):
  match type_name:
    case True{}: {==}
    case False{}: {==}

def Safety.total(bindings,token,type_name):
  +bindings = bindings
  +token = token
  +type_name = type_name
  (S.Field{0n,S.Table{S.extend_cells(bindings,L.hidden(token,type_name))},S.EmptyRecord{}},L.hide(bindings,token,type_name))
