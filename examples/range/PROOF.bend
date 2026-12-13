import Base
import ./LAWS.bend as Laws

# Removing one byte from both the length and the offset preserves the
# remaining space. With a zero offset the subtraction is the identity.
def Laws.range_exact(len, at, size):
  match len at:
    case 0n 0n:
      {==}
    case 0n 1n+a:
      {==}
    case 1n+n 0n:
      {==}
    case 1n+n 1n+a:
      Laws.range_exact(n, a, size)
