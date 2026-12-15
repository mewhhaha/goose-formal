import Base
import ./Safety.bend as Safety
import ./LAWS.bend as L

def L.save(negative, indexed, stamp, entry, source, unwinding,
    marked, count, deps, directory, length, compiler,
    size, old_entry, old_source, old_unwinding, old_marked, old_count,
    old_indexed, old_stamp, old_negative, old_deps, old_directory, old_length,
    old_compiler, old_size):
  {==}

def Safety.total(negative, indexed, stamp, entry, source, unwinding,
    marked, count, deps, directory, length, compiler,
    size, old_entry, old_source, old_unwinding, old_marked, old_count,
    old_indexed, old_stamp, old_negative, old_deps, old_directory, old_length,
    old_compiler, old_size):
  +entry = entry
  +source = source
  +unwinding = unwinding
  +marked = marked
  +count = count
  +indexed = indexed
  +stamp = stamp
  +negative = negative
  +deps = deps
  +directory = directory
  +length = length
  +compiler = compiler
  +size = size
  (L.saved(entry, source, unwinding, marked, count, indexed,
    stamp, negative, deps, directory, length, compiler,
    size),L.save(negative, indexed, stamp, entry, source, unwinding,
    marked, count, deps, directory, length, compiler,
    size, old_entry, old_source, old_unwinding, old_marked, old_count,
    old_indexed, old_stamp, old_negative, old_deps, old_directory, old_length,
    old_compiler, old_size))
