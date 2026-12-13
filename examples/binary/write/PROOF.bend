import Base
import ./LAWS.bend as Laws
import ./Write.bend as W

def Laws.append_bytes(xs, x):
  {==}

def Laws.read_back(xs, x):
  W.roundtrip(Laws.width(), Laws.little(), xs, x)
