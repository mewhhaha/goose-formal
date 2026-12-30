import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./BranchSource.bend as Q

# The source projection deliberately stops at cg_fail. Change only
# parallel and the very same empty lookup returns the updated body.
def stopped(+events: List<&2,List<&2,Nat>>,+log: Bool,+code: List<&2,Nat>,+failed: Bool,+node: Nat,+i: Nat,+test: Bool) ->
  {G.eval(Q.tree(),Q.inputs(events,log,code,[],False{},failed,node,i,test),S.Exact{}) == S.Fault{} : S.Value}:
  {==}

def silent(+events: List<&2,List<&2,Nat>>,+log: Bool,+code: List<&2,Nat>,+failed: Bool,+node: Nat,+i: Nat,+test: Bool) ->
  {G.eval(Q.tree(),Q.inputs(events,log,code,[],True{},failed,node,i,test),S.Exact{}) ==
   S.update(S.bit(True{}),G.lookup(Q.inputs(events,log,code,[],True{},failed,node,i,test),1n),22n) : S.Value}:
  {==}
