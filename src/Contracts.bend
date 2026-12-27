import Base
import ./Goose.bend as G
import ./Semantics.bend as S

# Each check uses the callee's parameter symbols. Insert it once,
# after all the argument lets and before the callee's first statement.
type Rules is Data:
  NoChecks{}
  CheckCall{function: Nat, condition: G.Expr, rest: Rules}
  CheckEntry{function: Nat, condition: G.Expr, rest: Rules}
  Summarize{function: Nat, condition: G.Expr, result: G.Expr, rest: Rules}

# Keep the original argument expressions, evaluation order and slot IDs.
# Replace only the callee block after every argument has been bound.
def substitute(frame: G.Expr, pre: G.Expr, result: G.Expr) -> G.Expr:
  match frame:
    case G.Let{slot, arg, rest}:
      G.Let{slot, arg, substitute(rest,pre,result)}
    case G.Block{body}:
      G.If{pre, G.Return{result}, G.Abort{}}
    case _:
      G.Abort{}

def insert(frame: G.Expr, pre: G.Expr) -> G.Expr:
  match frame:
    case G.Let{slot, arg, rest}:
      G.Let{slot, arg, insert(rest, pre)}
    case G.Block{body}:
      G.If{pre, G.Block{body}, G.Abort{}}
    # A ranked backedge binds its own arguments. Keep the hole so
    # Goose.descend plugs the smaller body into the successful arm.
    case G.Recur{}:
      G.If{pre, G.Recur{}, G.Abort{}}
    case _:
      G.Abort{}

# Check a recursive function only where another function calls it. Its own
# proof covers the recursion below that call, starting from the same
# condition, and doesn't check its own calls either.
def enter(frame: G.Expr, pre: G.Expr) -> G.Expr:
  match frame:
    case G.Let{slot, arg, rest}:
      G.Let{slot, arg, enter(rest, pre)}
    case G.Block{body}:
      G.If{pre, G.Block{body}, G.Abort{}}
    case G.Recur{}:
      G.Recur{}
    case _:
      G.Abort{}

def guard(rules: Rules, +id: Nat, +frame: G.Expr) -> G.Expr:
  match rules:
    case NoChecks{}:
      frame
    case Summarize{target, pre, result, rest}:
      Bool.pick(G.Expr, Nat.is_eq(id, target), substitute(frame,pre,result), guard(rest,id,frame))
    case CheckCall{target, pre, rest}:
      Bool.pick(G.Expr, Nat.is_eq(id, target), insert(frame, pre), guard(rest, id, frame))
    case CheckEntry{target, pre, rest}:
      Bool.pick(G.Expr, Nat.is_eq(id, target), enter(frame, pre), guard(rest, id, frame))

# Preserve evaluation order, including short-circuiting. Traverse
# argument expressions and callee bodies as well as the root function.
def enforce(e: G.Expr, +rules: Rules) -> G.Expr:
  match e:
    case G.SearchVia{record, field, key, narrow, target, other, column, small, wanted, start}:
      G.SearchVia{record,field,key,narrow,target,other,column,small,wanted,enforce(start,rules)}
    case G.Search{record, field, key, narrow, column, small, wanted, start}:
      G.Search{record,field,key,narrow,column,small,wanted,enforce(start,rules)}
    case G.LinkedRows{record, field, key, narrow, column, small, target, other, start}:
      G.LinkedRows{record,field,key,narrow,column,small,target,other,enforce(start,rules)}
    case G.GuardedRows{record, field, key, narrow, column, small, target, other, test, start}:
      G.GuardedRows{record,field,key,narrow,column,small,target,other,test,enforce(start,rules)}
    case G.Chain{record, field, key, narrow, gate, start}:
      G.Chain{record,field,key,narrow,gate,enforce(start,rules)}
    case G.Follow{record, field, key, narrow, gate, start}:
      G.Follow{record,field,key,narrow,gate,enforce(start,rules)}
    case G.Trail{record, field, key, below, limit, previous, at}:
      G.Trail{record,field,key,below,limit,previous,at}
    case G.OpenTable{record, field, target, other}:
      G.OpenTable{record,field,target,other}
    case G.Earlier{record, field, key, narrow}:
      G.Earlier{record,field,key,narrow}
    case G.Below{record, field, key, narrow, limit}:
      G.Below{record,field,key,narrow,enforce(limit,rules)}
    case G.RowsWithin{record, field, key, narrow, target, other}:
      G.RowsWithin{record,field,key,narrow,target,other}
    case G.ChildLists{record, field, first, next, others}:
      G.ChildLists{record,field,first,next,others}
    case G.Bitmap{record, data, summary, after}:
      G.Bitmap{record,data,summary,after}
    case G.ValidViews{record, field, lo, hi, bytes}:
      G.ValidViews{record,field,lo,hi,bytes}
    case G.ShortCells{record, field, key}:
      G.ShortCells{record,field,key}
    case G.Negatives{record, field, key}:
      G.Negatives{record,field,key}
    case G.SingleCells{record, field}:
      G.SingleCells{record,field}
    case G.Reaches{record, field, routes, last, start, depth}:
      G.Reaches{record,field,routes,last,start,depth}
    case G.Ends{record, field, routes, start}:
      G.Ends{record,field,routes,start}
    case G.Tours{record, field, other, hops, start}:
      G.Tours{record,field,other,hops,start}
    case G.VisitsTwo{record, field, other, hops, last, start, depth}:
      G.VisitsTwo{record,field,other,hops,last,start,depth}
    case G.ValidRuns{record, field, first, count, target}:
      G.ValidRuns{record,field,first,count,target}
    case G.RankedLayout{record, types, nodes, key, shape}:
      G.RankedLayout{record,types,nodes,key,shape}
    case G.RankedRegion{record,types,nodes,key,shape,arrays,tuple,first,memo}:
      G.RankedRegion{record,types,nodes,key,shape,arrays,tuple,first,memo}
    case G.RankedClone{record,types,nodes,key,depth,shape,arrays,tuple,first,fixed,growing}:
      G.RankedClone{record,types,nodes,key,depth,shape,arrays,tuple,first,fixed,growing}
    case G.RankedTail{record,types,nodes,key,shape,arrays,tuple,first,fixed,memo,tails}:
      G.RankedTail{record,types,nodes,key,shape,arrays,tuple,first,fixed,memo,tails}
    case G.RankedFrame{record,types,nodes,key,shape,arrays,tuple,first,fixed,memo,tails,frames}:
      G.RankedFrame{record,types,nodes,key,shape,arrays,tuple,first,fixed,memo,tails,frames}
    case G.RankedStorage{record,types,nodes,key,shape,arrays,tuple,first,fixed}:
      G.RankedStorage{record,types,nodes,key,shape,arrays,tuple,first,fixed}
    case G.RankedPrefix{record,types,nodes,key,shape,arrays}:
      G.RankedPrefix{record,types,nodes,key,shape,arrays}
    case G.RankedImage{record, types, nodes, key, shape,arrays}:
      G.RankedImage{record,types,nodes,key,shape,arrays}
    case G.Walk{record, field, slot, test, stop, found, step, finish}:
      G.Walk{record,field,slot,enforce(test,rules),enforce(stop,rules),enforce(found,rules),
        enforce(step,rules),enforce(finish,rules)}
    case G.Passes{record, extent, field, slot, test, step, next}:
      G.Passes{record,extent,field,slot,enforce(test,rules),enforce(step,rules),enforce(next,rules)}
    case G.Span{source,slot,stop,found,finish}:
      G.Span{source,slot,enforce(stop,rules),enforce(found,rules),enforce(finish,rules)}
    case G.Across{source,body}:
      G.Across{source,enforce(body,rules)}
    case G.Each{src, item, ix, acc, body, finish}:
      G.Each{src,item,ix,acc,enforce(body,rules),enforce(finish,rules)}
    case G.GrowRecord{array,target,bytes}:
      G.GrowRecord{array,target,bytes}
    case G.GrowThrough{array,last,bytes}:
      G.GrowThrough{array,last,bytes}
    case G.ScratchByte{byte,padding}:
      G.ScratchByte{byte,padding}
    case G.CursorPrefix{result}:
      G.CursorPrefix{result}
    case G.ZeroBytes{n}:
      G.ZeroBytes{n}
    case G.CursorSuffix{data,start}:
      G.CursorSuffix{data,start}
    case G.SignedText{value}:
      G.SignedText{value}
    case G.SliceGroups{signed,dest,offset,input}:
      G.SliceGroups{signed,dest,offset,input}
    case G.GrowScalar{array,target}:
      G.GrowScalar{array,target}
    case G.Loop{limit, out, state, body}:
      G.Loop{limit,out,state,enforce(body,rules)}
    case G.RankedTree{record,keys,links,body}:
      G.RankedTree{record,keys,links,enforce(body,rules)}
    case G.DepthTree{record,keys,links,body}:
      G.DepthTree{record,keys,links,enforce(body,rules)}
    case G.Deep{record,links,limit,body}:
      G.Deep{record,links,limit,enforce(body,rules)}
    case G.Rounds{limit,body}:
      G.Rounds{limit,enforce(body,rules)}
    case G.Expanded{body}:
      G.Expanded{enforce(body,rules)}
    case G.Ranked{record,keys,links,body}:
      G.Ranked{record,keys,links,enforce(body,rules)}
    case G.Limited{last,depth,body}:
      G.Limited{last,depth,enforce(body,rules)}
    case G.LimitedRows{record,table,body}:
      G.LimitedRows{record,table,enforce(body,rules)}
    case G.Recur{}:
      G.Recur{}
    case G.ShortFold{owner,cursor,acc,tmp,gate,step}:
      G.ShortFold{owner,cursor,acc,tmp,enforce(gate,rules),enforce(step,rules)}
    case G.Fold{owner,cursor,acc,tmp,gate,step}:
      G.Fold{owner,cursor,acc,tmp,enforce(gate,rules),enforce(step,rules)}
    case G.Relay{owner,source,field,cursor,tmp,gate,step}:
      G.Relay{owner,source,field,cursor,tmp,enforce(gate,rules),enforce(step,rules)}
    case G.Step{out, state, body, rest}:
      G.Step{out,state,enforce(body,rules),enforce(rest,rules)}
    case G.SignedShr{x,y}:
      G.SignedShr{enforce(x,rules),enforce(y,rules)}
    case G.Abort{}:
      G.Abort{}
    case G.Update{i, ordinal, x}:
      G.Update{i, ordinal, enforce(x, rules)}
    case G.Member{i, ordinal}:
      G.Member{i, ordinal}
    case G.Name{i}:
      G.Name{i}
    case G.Known{frame,shape,slot}:
      G.Known{frame,shape,slot}
    case G.Boolean{b}:
      G.Boolean{b}
    case G.Boundary{sign, bits}:
      G.Boundary{sign, bits}
    case G.Power{bits}:
      G.Power{bits}
    case G.Integer{i}:
      G.Integer{i}
    case G.Literal32{groups}:
      G.Literal32{groups}
    case G.WidenUnsigned{source,target,x}:
      G.WidenUnsigned{source,target,enforce(x,rules)}
    case G.Magnitude{groups}:
      G.Magnitude{groups}
    case G.NamedMagnitude{slot,groups}:
      G.NamedMagnitude{slot,groups}
    case G.NamedLimit{slot,bits}:
      G.NamedLimit{slot,bits}
    case G.NamedPower{slot, bits}:
      G.NamedPower{slot, bits}
    case G.Constant{slot, n}:
      G.Constant{slot, n}
    case G.Length{x}:
      G.Length{enforce(x, rules)}
    case G.AsSlice{x}:
      G.AsSlice{enforce(x, rules)}
    case G.Part{x}:
      G.Part{enforce(x, rules)}
    case G.Index{x, y}:
      G.Index{enforce(x, rules), enforce(y, rules)}
    case G.Column{x, y}:
      G.Column{enforce(x, rules), enforce(y, rules)}
    case G.Endpoint{x, y}:
      G.Endpoint{enforce(x, rules), enforce(y, rules)}
    case G.Limit{x, y}:
      G.Limit{enforce(x, rules), enforce(y, rules)}
    case G.Slice{x, y}:
      G.Slice{enforce(x, rules), enforce(y, rules)}
    case G.While{x, y, op, b}:
      G.While{enforce(x, rules), enforce(y, rules), op, b}
    case G.Literal{xs}:
      G.Literal{xs}
    case G.EmptyView{}:
      G.EmptyView{}
    case G.EmptyBytes{}:
      G.EmptyBytes{}
    case G.Append{x, y}:
      G.Append{enforce(x, rules), enforce(y, rules)}
    case G.NoRows{}:
      G.NoRows{}
    case G.EmptyRow{}:
      G.EmptyRow{}
    case G.MaskWord{width}:
      G.MaskWord{width}
    case G.RowCell{x, y}:
      G.RowCell{enforce(x, rules), enforce(y, rules)}
    case G.EmptyFields{}:
      G.EmptyFields{}
    case G.Fields{i, x, y}:
      G.Fields{i, enforce(x, rules), enforce(y, rules)}
    case G.PushRow{x, y}:
      G.PushRow{enforce(x, rules), enforce(y, rules)}
    case G.Revise{x, y}:
      G.Revise{enforce(x, rules), enforce(y, rules)}
    case G.Resize{x, y}:
      G.Resize{enforce(x, rules), enforce(y, rules)}
    case G.Fit{x, y}:
      G.Fit{enforce(x, rules), enforce(y, rules)}
    case G.Clear{x}:
      G.Clear{enforce(x, rules)}
    case G.Linked{x, y}:
      G.Linked{enforce(x, rules), enforce(y, rules)}
    case G.Push{x, y}:
      G.Push{enforce(x, rules), enforce(y, rules)}
    case G.StoreByte{x, y}:
      G.StoreByte{enforce(x, rules), enforce(y, rules)}
    case G.Shr{x, y}:
      G.Shr{enforce(x, rules), enforce(y, rules)}
    case G.Unsigned{x}:
      G.Unsigned{enforce(x, rules)}
    case G.CheckedNarrow{w, x}:
      G.CheckedNarrow{w, enforce(x, rules)}
    case G.Narrow{w, x}:
      G.Narrow{w, enforce(x, rules)}
    case G.Advance{x, y}:
      G.Advance{enforce(x, rules), enforce(y, rules)}
    case G.Pair{x, y}:
      G.Pair{enforce(x, rules), enforce(y, rules)}
    case G.First{x}:
      G.First{enforce(x, rules)}
    case G.Second{x}:
      G.Second{enforce(x, rules)}
    case G.Settle{x}:
      G.Settle{enforce(x, rules)}
    case G.DropRow{x}:
      G.DropRow{enforce(x, rules)}
    case G.From32{x}:
      G.From32{enforce(x, rules)}
    case G.Ctz64{x}:
      G.Ctz64{enforce(x, rules)}
    case G.From64{x}:
      G.From64{enforce(x, rules)}
    case G.To32{x}:
      G.To32{enforce(x, rules)}
    case G.To64{x}:
      G.To64{enforce(x, rules)}
    case G.FloatBytes{x}:
      G.FloatBytes{enforce(x, rules)}
    case G.Demote{x}:
      G.Demote{enforce(x, rules)}
    case G.Promote{x}:
      G.Promote{enforce(x, rules)}
    case G.Ordered{x}:
      G.Ordered{enforce(x, rules)}
    case G.WrapI8{x}:
      G.WrapI8{enforce(x, rules)}
    case G.WrapI16{x}:
      G.WrapI16{enforce(x, rules)}
    case G.Widen8{x}:
      G.Widen8{enforce(x, rules)}
    case G.CastInt{k, x}:
      G.CastInt{k, enforce(x, rules)}
    case G.Widen16{x}:
      G.Widen16{enforce(x, rules)}
    case G.Cast32{x}:
      G.Cast32{enforce(x,rules)}
    case G.Widen32{x}:
      G.Widen32{enforce(x, rules)}
    case G.CheckedSigned{k, x}:
      G.CheckedSigned{k,enforce(x,rules)}
    case G.Reinterpret{w, x}:
      G.Reinterpret{w, enforce(x, rules)}
    case G.CastU64{x}:
      G.CastU64{enforce(x, rules)}
    case G.WrapU64{x}:
      G.WrapU64{enforce(x, rules)}
    case G.Not{x}:
      G.Not{enforce(x, rules)}
    case G.Call{+id, frame}:
      G.Call{id, guard(rules, id, enforce(frame, rules))}
    case G.Compute32{op, x, y}:
      G.Compute32{op, enforce(x, rules), enforce(y, rules)}
    case G.Compute{op, check, x, y}:
      G.Compute{op, check, enforce(x, rules), enforce(y, rules)}
    case G.Binary{op, x, y}:
      G.Binary{op, enforce(x, rules), enforce(y, rules)}
    case G.If{c, y, n}:
      G.If{enforce(c, rules), enforce(y, rules), enforce(n, rules)}
    case G.Let{i, x, body}:
      G.Let{i, enforce(x, rules), enforce(body, rules)}
    case G.Block{x}:
      G.Block{enforce(x, rules)}
    case G.Share{x}:
      G.Share{enforce(x, rules)}
    case G.Return{x}:
      G.Return{enforce(x, rules)}
