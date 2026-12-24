import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./LiveState.bend as D
import ./LiveSummary.bend as M
import ./Model.bend as Model
import ./Requires.bend as Requires
import ./Semantics.bend as S

# D.final writes out the whole update: the counters, the cell, the three
# bitmaps with their summaries, the publication and the dirty lists.
law set_live:
  for +roots: List<&2, List<&2, Nat>>
  for +cells: List<&2, List<&2, Nat>>
  for +frames: List<&2, List<&2, Nat>>
  for +keys: List<&2, List<&2, Nat>>
  for +clock: Nat
  for +globals: Nat
  for +bits: List<&2, List<&2, Nat>>
  for +words: List<&2, List<&2, Nat>>
  for +holders: List<&2, List<&2, Nat>>
  for +holding: List<&2, List<&2, Nat>>
  for +groups: List<&2, List<&2, Nat>>
  for +live: Nat
  for +grown: Nat
  for +epoch: Nat
  for +discovery: Bool
  for +island: Nat
  for +local: List<&2, List<&2, Nat>>
  for +nearby: List<&2, List<&2, Nat>>
  for +dirty: List<&2, List<&2, Nat>>
  for +marked: List<&2, List<&2, Nat>>
  for +slots: List<&2, List<&2, Nat>>
  for +worker: Bool
  for +mutated: Nat
  for +places: List<&2, List<&2, Nat>>
  for +x: Nat
  for +on: Bool
  for ok: {G.eval(Requires.entry(),C.inputs(roots,cells,frames,keys,clock,globals,bits,words,holders,holding,groups,live,grown,epoch,discovery,island,local,nearby,dirty,marked,slots,worker,mutated,places,x,on),S.Exact{}) == S.bit(True{}) : S.Value}
  {Model.run(roots,cells,frames,keys,clock,globals,bits,words,holders,holding,groups,live,grown,epoch,discovery,island,local,nearby,dirty,marked,slots,worker,mutated,places,x,on) == S.Good{D.record(D.Fixed{keys,holders,discovery,island,worker,places},D.final(D.Fixed{keys,holders,discovery,island,worker,places},D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated},S.bits64(x),on))} : S.Value}

# If the scans accept the three pairs of tables before the call, they accept
# them after it. after is any cursor that a later scan may start from.
law scannable:
  for +roots: List<&2, List<&2, Nat>>
  for +cells: List<&2, List<&2, Nat>>
  for +frames: List<&2, List<&2, Nat>>
  for +keys: List<&2, List<&2, Nat>>
  for +clock: Nat
  for +globals: Nat
  for +bits: List<&2, List<&2, Nat>>
  for +words: List<&2, List<&2, Nat>>
  for +holders: List<&2, List<&2, Nat>>
  for +holding: List<&2, List<&2, Nat>>
  for +groups: List<&2, List<&2, Nat>>
  for +live: Nat
  for +grown: Nat
  for +epoch: Nat
  for +discovery: Bool
  for +island: Nat
  for +local: List<&2, List<&2, Nat>>
  for +nearby: List<&2, List<&2, Nat>>
  for +dirty: List<&2, List<&2, Nat>>
  for +marked: List<&2, List<&2, Nat>>
  for +slots: List<&2, List<&2, Nat>>
  for +worker: Bool
  for +mutated: Nat
  for +places: List<&2, List<&2, Nat>>
  for +x: Nat
  for +on: Bool
  for +after: Nat
  for +ok: {G.eval(Requires.entry(),C.inputs(roots,cells,frames,keys,clock,globals,bits,words,holders,holding,groups,live,grown,epoch,discovery,island,local,nearby,dirty,marked,slots,worker,mutated,places,x,on),S.Exact{}) == S.bit(True{}) : S.Value}
  for valid: {M.scanned(S.Good{D.record(D.Fixed{keys,holders,discovery,island,worker,places},D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated})},after) == S.bit(True{}) : S.Value}
  {M.scanned(Model.run(roots,cells,frames,keys,clock,globals,bits,words,holders,holding,groups,live,grown,epoch,discovery,island,local,nearby,dirty,marked,slots,worker,mutated,places,x,on),after) == S.bit(True{}) : S.Value}
