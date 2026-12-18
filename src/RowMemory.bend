import Base
import ./Semantics.bend as S
import ./Wasm.bend as W

type Pointers is Data:
  At{record: Nat, data: Nat, header: Nat}

def base(ptrs: Pointers) -> Nat:
  match ptrs:
    case At{a,p,h}: a

def first(ptrs: Pointers) -> Nat:
  match ptrs:
    case At{a,p,h}: p

def header(ptrs: Pointers) -> Nat:
  match ptrs:
    case At{a,p,h}: h

def payload(r: W.Slot) -> W.Slot:
  match r:
    case W.Record{ptr,at,W.Cell{off,W.Inline{a},rest}}: a
    case W.Record{ptr,at,W.Cell{off,W.Header{h,a},rest}}: a
    case _: W.Unknown{}

def head(r: W.Slot) -> W.Slot:
  match r:
    case W.Record{ptr,at,W.Cell{+off,W.Inline{a},rest}}:
      W.Record{ptr,off,W.Cell{off,W.Inline{a},rest}}
    case W.Record{ptr,at,W.Cell{off,x,rest}}: x
    case _: W.Unknown{}

def address(a: W.Slot, i: Nat) -> W.Slot:
  match a:
    case W.Rows{ptr,stride,cols,xs}: W.row_pointer(ptr,stride,cols,xs,i)
    case _: W.Unknown{}

def data(a: W.Slot, i: Nat) -> W.Slot:
  match a:
    case W.Rows{ptr,stride,cols,xs}: W.project(cols,S.row_at(xs,i))
    case _: W.Unknown{}
