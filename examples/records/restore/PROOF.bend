import Base
import ./Safety.bend as Safety
import ./LAWS.bend as L

def L.restore(old_negative, old_stamp, old_entry, old_source, old_unwinding, old_marked,
    old_count, old_deps, old_directory, old_length, old_compiler, old_size,
    entry, source, unwinding, marked, count, stamp,
    negative, deps, directory, length, compiler, size):
  {==}

def Safety.total(old_negative, old_stamp, old_entry, old_source, old_unwinding, old_marked,
    old_count, old_deps, old_directory, old_length, old_compiler, old_size,
    entry, source, unwinding, marked, count, stamp,
    negative, deps, directory, length, compiler, size):
  +entry = entry
  +source = source
  +unwinding = unwinding
  +marked = marked
  +count = count
  +stamp = stamp
  +negative = negative
  +deps = deps
  +directory = directory
  +length = length
  +compiler = compiler
  +size = size
  (L.restored(entry, source, unwinding, marked, count, stamp,
    negative, deps, directory, length, compiler, size),L.restore(old_negative, old_stamp, old_entry, old_source, old_unwinding, old_marked,
    old_count, old_deps, old_directory, old_length, old_compiler, old_size,
    entry, source, unwinding, marked, count, stamp,
    negative, deps, directory, length, compiler, size))
