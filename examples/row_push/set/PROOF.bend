import Base
import ./LAWS.bend as L
import ./Safety.bend as Safety

def L.append_set(rows):
  {==}

def Safety.total(rows):
  +rows = rows
  (L.inserted(rows),L.append_set(rows))
