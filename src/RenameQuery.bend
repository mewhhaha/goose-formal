import Base
import ./Goose.bend as G
import ./Rename.bend as R
import ./RenameRun.bend as X
import ./Semantics.bend as S
import ./SizeTotal.bend as U

def both(+a: Bool,+b: Bool,one: {a == True{} : Bool},two: {b == True{} : Bool}) -> {Bool.and(a,b) == True{} : Bool}:
  %Equal.sym(Bool,a,True{},one) : {Bool.and(_,b) == True{} : Bool}
  two

# Moving slots commutes with each way a loop is unrolled.
def walk(+n: Nat,+m: R.Moves,+x: Nat,+a: G.Expr,+b: G.Expr,+d: G.Expr,+s: G.Expr,+t: G.Expr) ->
  {R.move(G.walk(n,x,a,b,d,s,t),m) ==
   G.walk(n,R.name(R.slots(m),x),R.move(a,m),R.move(b,m),R.move(d,m),R.move(s,m),R.move(t,m)) : G.Expr}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      +rest = R.move(G.walk(k,x,a,b,d,s,t),m)
      %walk(k,m,x,a,b,d,s,t) :
        {G.If{R.move(a,m),G.If{R.move(b,m),R.move(d,m),G.Let{R.name(R.slots(m),x),R.move(s,m),rest}},R.move(t,m)} ==
         G.If{R.move(a,m),G.If{R.move(b,m),R.move(d,m),G.Let{R.name(R.slots(m),x),R.move(s,m),_}},R.move(t,m)} : G.Expr}
      {==}

def fold_step(+o: Nat,c: Nat,+a: Nat,+t: Nat,g: G.Expr,s: G.Expr,rest: G.Expr) -> G.Expr:
  G.If{g,G.Let{t,s,G.Let{c,G.Second{G.Name{t}},G.Let{a,G.First{G.First{G.Name{t}}},G.Let{o,G.Second{G.First{G.Name{t}}},rest}}}},G.Pair{G.Name{a},G.Name{o}}}

def fold(+n: Nat,+m: R.Moves,+o: Nat,+c: Nat,+a: Nat,+t: Nat,+g: G.Expr,+s: G.Expr) ->
  {R.move(G.fold(n,o,c,a,t,g,s),m) == G.fold(n,R.name(R.slots(m),o),R.name(R.slots(m),c),R.name(R.slots(m),a),R.name(R.slots(m),t),R.move(g,m),R.move(s,m)) : G.Expr}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      +rest = R.move(G.fold(k,o,c,a,t,g,s),m)
      +start = fold_step(R.name(R.slots(m),o),R.name(R.slots(m),c),R.name(R.slots(m),a),R.name(R.slots(m),t),R.move(g,m),R.move(s,m),rest)
      %fold(k,m,o,c,a,t,g,s) :
        {start == fold_step(R.name(R.slots(m),o),R.name(R.slots(m),c),R.name(R.slots(m),a),R.name(R.slots(m),t),R.move(g,m),R.move(s,m),_) : G.Expr}
      {==}

def short_step(+o: Nat,c: Nat,+a: Nat,+t: Nat,g: G.Expr,s: G.Expr,rest: G.Expr) -> G.Expr:
  G.If{g,G.Let{t,s,G.Let{c,G.Second{G.Name{t}},G.Let{a,G.First{G.First{G.Name{t}}},G.Let{o,G.Second{G.First{G.Name{t}}},G.If{G.Name{a},G.Pair{G.Name{a},G.Name{o}},rest}}}}},G.Pair{G.Name{a},G.Name{o}}}

def short(+n: Nat,+m: R.Moves,+o: Nat,+c: Nat,+a: Nat,+t: Nat,+g: G.Expr,+s: G.Expr) ->
  {R.move(G.short_fold(n,o,c,a,t,g,s),m) == G.short_fold(n,R.name(R.slots(m),o),R.name(R.slots(m),c),R.name(R.slots(m),a),R.name(R.slots(m),t),R.move(g,m),R.move(s,m)) : G.Expr}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      +rest = R.move(G.short_fold(k,o,c,a,t,g,s),m)
      +start = short_step(R.name(R.slots(m),o),R.name(R.slots(m),c),R.name(R.slots(m),a),R.name(R.slots(m),t),R.move(g,m),R.move(s,m),rest)
      %short(k,m,o,c,a,t,g,s) :
        {start == short_step(R.name(R.slots(m),o),R.name(R.slots(m),c),R.name(R.slots(m),a),R.name(R.slots(m),t),R.move(g,m),R.move(s,m),_) : G.Expr}
      {==}

def plugged(+e: G.Expr,+m: R.Moves,+links: Nat,+child: G.Expr) ->
  {R.move(G.plug(e,links,child),m) == G.plug(R.move(e,m),links,R.move(child,m)) : G.Expr}:
  match e:
    case G.Abort{}: {==}
    case G.Name{+a}: {==}
    case G.Member{+a,+b}: {==}
    case G.Update{+a,+b,+c}: {==}
    case G.Boolean{+a}: {==}
    case G.Constant{+a,+b}: {==}
    case G.NamedPower{+a,+b}: {==}
    case G.NamedLimit{+a,+b}: {==}
    case G.NamedMagnitude{+a,+b}: {==}
    case G.Literal32{+a}: {==}
    case G.WidenUnsigned{+a,+b,+c}: {==}
    case G.Magnitude{+a}: {==}
    case G.Integer{+a}: {==}
    case G.Boundary{+a,+b}: {==}
    case G.Power{+a}: {==}
    case G.Length{+a}: {==}
    case G.Index{+a,+b}: {==}
    case G.Column{+a,+b}: {==}
    case G.OpenTable{+a,+b,+c,+d}: {==}
    case G.Earlier{+a,+b,+c,+d}: {==}
    case G.RowsWithin{+a,+b,+c,+d,+e,+f}: {==}
    case G.Bitmap{+a,+b,+c,+d}: {==}
    case G.ValidViews{+a,+b,+c,+d,+e}: {==}
    case G.RankedLayout{+a,+b,+c,+d,+e}: {==}
    case G.RankedRegion{+a,+b,+c,+d,+e,+f,+g,+h,+i}: {==}
    case G.RankedClone{+a,+b,+c,+d,+e,+f,+g,+h,+i,+j,+k}: {==}
    case G.RankedTail{+a,+b,+c,+d,+e,+f,+g,+h,+i,+j,+l}: {==}
    case G.RankedFrame{+a,+b,+c,+d,+e,+f,+g,+h,+i,+j,+l,+z}: {==}
    case G.RankedStorage{+a,+b,+c,+d,+e,+f,+g,+h,+i}: {==}
    case G.RankedImage{+a,+b,+c,+d,+e,+f}: {==}
    case G.SearchVia{+a,+b,+c,+d,+e,+f,+g,+h,+i,+j}: {==}
    case G.Search{+a,+b,+c,+d,+e,+f,+g,+h}: {==}
    case G.LinkedRows{+a,+b,+c,+d,+e,+f,+g,+h,+i}: {==}
    case G.GuardedRows{+a,+b,+c,+d,+e,+f,+g,+h,+i,+j}: {==}
    case G.Chain{+a,+b,+c,+d,+e,+f}: {==}
    case G.Follow{+a,+b,+c,+d,+e,+f}: {==}
    case G.Walk{+a,+b,+c,+d,+e,+f,+g,+h}:
      +goal = G.walk(links,R.name(R.slots(m),c),G.plug(R.move(d,m),links,R.move(child,m)),G.plug(R.move(e,m),links,R.move(child,m)),G.plug(R.move(f,m),links,R.move(child,m)),G.plug(R.move(g,m),links,R.move(child,m)),G.plug(R.move(h,m),links,R.move(child,m)))
      %Equal.sym(G.Expr,R.move(G.walk(links,c,G.plug(d,links,child),G.plug(e,links,child),G.plug(f,links,child),G.plug(g,links,child),G.plug(h,links,child)),m),G.walk(links,R.name(R.slots(m),c),R.move(G.plug(d,links,child),m),R.move(G.plug(e,links,child),m),R.move(G.plug(f,links,child),m),R.move(G.plug(g,links,child),m),R.move(G.plug(h,links,child),m)),
        walk(links,m,c,G.plug(d,links,child),G.plug(e,links,child),G.plug(f,links,child),G.plug(g,links,child),G.plug(h,links,child))) : {_ == goal : G.Expr}
      %plugged(d,m,links,child) :
        {G.walk(links,R.name(R.slots(m),c),R.move(G.plug(d,links,child),m),R.move(G.plug(e,links,child),m),R.move(G.plug(f,links,child),m),R.move(G.plug(g,links,child),m),R.move(G.plug(h,links,child),m)) == G.walk(links,R.name(R.slots(m),c),_,G.plug(R.move(e,m),links,R.move(child,m)),G.plug(R.move(f,m),links,R.move(child,m)),G.plug(R.move(g,m),links,R.move(child,m)),G.plug(R.move(h,m),links,R.move(child,m))) : G.Expr}
      %plugged(e,m,links,child) :
        {G.walk(links,R.name(R.slots(m),c),R.move(G.plug(d,links,child),m),R.move(G.plug(e,links,child),m),R.move(G.plug(f,links,child),m),R.move(G.plug(g,links,child),m),R.move(G.plug(h,links,child),m)) == G.walk(links,R.name(R.slots(m),c),R.move(G.plug(d,links,child),m),_,G.plug(R.move(f,m),links,R.move(child,m)),G.plug(R.move(g,m),links,R.move(child,m)),G.plug(R.move(h,m),links,R.move(child,m))) : G.Expr}
      %plugged(f,m,links,child) :
        {G.walk(links,R.name(R.slots(m),c),R.move(G.plug(d,links,child),m),R.move(G.plug(e,links,child),m),R.move(G.plug(f,links,child),m),R.move(G.plug(g,links,child),m),R.move(G.plug(h,links,child),m)) == G.walk(links,R.name(R.slots(m),c),R.move(G.plug(d,links,child),m),R.move(G.plug(e,links,child),m),_,G.plug(R.move(g,m),links,R.move(child,m)),G.plug(R.move(h,m),links,R.move(child,m))) : G.Expr}
      %plugged(g,m,links,child) :
        {G.walk(links,R.name(R.slots(m),c),R.move(G.plug(d,links,child),m),R.move(G.plug(e,links,child),m),R.move(G.plug(f,links,child),m),R.move(G.plug(g,links,child),m),R.move(G.plug(h,links,child),m)) == G.walk(links,R.name(R.slots(m),c),R.move(G.plug(d,links,child),m),R.move(G.plug(e,links,child),m),R.move(G.plug(f,links,child),m),_,G.plug(R.move(h,m),links,R.move(child,m))) : G.Expr}
      %plugged(h,m,links,child) :
        {G.walk(links,R.name(R.slots(m),c),R.move(G.plug(d,links,child),m),R.move(G.plug(e,links,child),m),R.move(G.plug(f,links,child),m),R.move(G.plug(g,links,child),m),R.move(G.plug(h,links,child),m)) == G.walk(links,R.name(R.slots(m),c),R.move(G.plug(d,links,child),m),R.move(G.plug(e,links,child),m),R.move(G.plug(f,links,child),m),R.move(G.plug(g,links,child),m),_) : G.Expr}
      {==}
    case G.Span{+a,+b,+c,+d,+e}: {==}
    case G.Endpoint{+a,+b}: {==}
    case G.Limit{+a,+b}: {==}
    case G.Slice{+a,+b}: {==}
    case G.While{+a,+b,+c,+d}: {==}
    case G.Advance{+a,+b}: {==}
    case G.EmptyBytes{}: {==}
    case G.EmptyView{}: {==}
    case G.Literal{+a}: {==}
    case G.Append{+a,+b}: {==}
    case G.EmptyRow{}: {==}
    case G.NoRows{}: {==}
    case G.MaskWord{+a}: {==}
    case G.RowCell{+a,+b}: {==}
    case G.EmptyFields{}: {==}
    case G.Fields{+i,+a,+b}: {==}
    case G.PushRow{+a,+b}: {==}
    case G.Revise{+a,+b}: {==}
    case G.Push{+a,+b}: {==}
    case G.StoreByte{+a,+b}: {==}
    case G.Unsigned{+a}: {==}
    case G.Narrow{+a,+b}: {==}
    case G.CheckedNarrow{+a,+b}: {==}
    case G.Shr{+a,+b}: {==}
    case G.SignedShr{+a,+b}: {==}
    case G.Loop{+a,+b,+c,+d}: {==}
    case G.RankedTree{+a,+b,+c,+d}: {==}
    case G.DepthTree{+a,+b,+c,+d}: {==}
    case G.Expanded{+a}: {==}
    case G.Ranked{+a,+b,+c,+d}: {==}
    case G.Recur{}: {==}
    case G.ShortFold{+a,+b,+c,+d,+e,+f}:
      +goal = G.short_fold(links,R.name(R.slots(m),a),R.name(R.slots(m),b),R.name(R.slots(m),c),R.name(R.slots(m),d),R.move(e,m),G.plug(R.move(f,m),links,R.move(child,m)))
      %Equal.sym(G.Expr,R.move(G.short_fold(links,a,b,c,d,e,G.plug(f,links,child)),m),G.short_fold(links,R.name(R.slots(m),a),R.name(R.slots(m),b),R.name(R.slots(m),c),R.name(R.slots(m),d),R.move(e,m),R.move(G.plug(f,links,child),m)),
        short(links,m,a,b,c,d,e,G.plug(f,links,child))) : {_ == goal : G.Expr}
      %plugged(f,m,links,child) : {G.short_fold(links,R.name(R.slots(m),a),R.name(R.slots(m),b),R.name(R.slots(m),c),R.name(R.slots(m),d),R.move(e,m),R.move(G.plug(f,links,child),m)) == G.short_fold(links,R.name(R.slots(m),a),R.name(R.slots(m),b),R.name(R.slots(m),c),R.name(R.slots(m),d),R.move(e,m),_) : G.Expr}
      {==}
    case G.Fold{+a,+b,+c,+d,+e,+f}:
      +goal = G.fold(links,R.name(R.slots(m),a),R.name(R.slots(m),b),R.name(R.slots(m),c),R.name(R.slots(m),d),R.move(e,m),G.plug(R.move(f,m),links,R.move(child,m)))
      %Equal.sym(G.Expr,R.move(G.fold(links,a,b,c,d,e,G.plug(f,links,child)),m),G.fold(links,R.name(R.slots(m),a),R.name(R.slots(m),b),R.name(R.slots(m),c),R.name(R.slots(m),d),R.move(e,m),R.move(G.plug(f,links,child),m)),
        fold(links,m,a,b,c,d,e,G.plug(f,links,child))) : {_ == goal : G.Expr}
      %plugged(f,m,links,child) : {G.fold(links,R.name(R.slots(m),a),R.name(R.slots(m),b),R.name(R.slots(m),c),R.name(R.slots(m),d),R.move(e,m),R.move(G.plug(f,links,child),m)) == G.fold(links,R.name(R.slots(m),a),R.name(R.slots(m),b),R.name(R.slots(m),c),R.name(R.slots(m),d),R.move(e,m),_) : G.Expr}
      {==}
    case G.ScratchByte{+a,+b}: {==}
    case G.CursorPrefix{+a}: {==}
    case G.ZeroBytes{+a}: {==}
    case G.AsSlice{+a}: {==}
    case G.Part{+a}: {==}
    case G.CursorSuffix{+a,+b}: {==}
    case G.SignedText{+a}: {==}
    case G.SliceGroups{+a,+b,+c,+d}: {==}
    case G.GrowScalar{+a,+b}: {==}
    case G.GrowRecord{+a,+b,+c}: {==}
    case G.GrowThrough{+a,+b,+c}: {==}
    case G.Each{+a,+b,+c,+d,+e,+f}: {==}
    case G.Step{+a,+b,+c,+d}: {==}
    case G.Pair{+a,+b}:
      %plugged(a,m,links,child) :
        {G.Pair{R.move(G.plug(a,links,child),m),R.move(G.plug(b,links,child),m)} == G.Pair{_,G.plug(R.move(b,m),links,R.move(child,m))} : G.Expr}
      %plugged(b,m,links,child) :
        {G.Pair{R.move(G.plug(a,links,child),m),R.move(G.plug(b,links,child),m)} == G.Pair{R.move(G.plug(a,links,child),m),_} : G.Expr}
      {==}
    case G.First{+a}: {==}
    case G.Second{+a}: {==}
    case G.From32{+a}: {==}
    case G.Ctz64{+a}: {==}
    case G.From64{+a}: {==}
    case G.To32{+a}: {==}
    case G.To64{+a}: {==}
    case G.Demote{+a}: {==}
    case G.Promote{+a}: {==}
    case G.Ordered{+a}: {==}
    case G.WrapI8{+a}: {==}
    case G.WrapI16{+a}: {==}
    case G.Widen16{+a}: {==}
    case G.Cast32{+a}: {==}
    case G.Widen32{+a}: {==}
    case G.CheckedSigned{+a,+b}: {==}
    case G.Reinterpret{+a,+b}: {==}
    case G.Call{+a,+b}:
      %plugged(b,m,links,child) :
        {G.Call{R.name(R.calls(m),a),R.move(G.plug(b,links,child),m)} == G.Call{R.name(R.calls(m),a),_} : G.Expr}
      {==}
    case G.CastU64{+a}: {==}
    case G.WrapU64{+a}: {==}
    case G.Not{+a}:
      %plugged(a,m,links,child) :
        {G.Not{R.move(G.plug(a,links,child),m)} == G.Not{_} : G.Expr}
      {==}
    case G.Compute32{+a,+b,+c}: {==}
    case G.Below{+a,+b,+c,+d,+e}: {==}
    case G.ChildLists{+a,+b,+c,+d,+e}: {==}
    case G.ShortCells{+a,+b,+c}: {==}
    case G.Negatives{+a,+b,+c}: {==}
    case G.SingleCells{+a,+b}: {==}
    case G.Reaches{+a,+b,+c,+d,+e,+f}: {==}
    case G.Ends{+a,+b,+c,+d}: {==}
    case G.Tours{+a,+b,+c,+d,+e}: {==}
    case G.VisitsTwo{+a,+b,+c,+d,+e,+f,+g}: {==}
    case G.ValidRuns{+a,+b,+c,+d,+e}: {==}
    case G.RankedPrefix{+a,+b,+c,+d,+e,+f}: {==}
    case G.Trail{+a,+b,+c,+d,+e,+f,+g}: {==}
    case G.Known{+a,+b,+c}: {==}
    case G.Passes{+a,+b,+c,+d,+e,+f,+g}: {==}
    case G.Across{+a,+b}: {==}
    case G.Resize{+a,+b}: {==}
    case G.Fit{+a,+b}: {==}
    case G.Clear{+a}: {==}
    case G.DropRow{+a}: {==}
    case G.Linked{+a,+b}: {==}
    case G.Deep{+a,+b,+c,+d}: {==}
    case G.Rounds{+a,+b}: {==}
    case G.Limited{+a,+b,+c}: {==}
    case G.LimitedRows{+a,+b,+c}: {==}
    case G.Relay{+a,+b,+c,+d,+e,+f,+g}: {==}
    case G.Settle{+a}: {==}
    case G.Widen8{+a}: {==}
    case G.CastInt{+a,+b}: {==}
    case G.FloatBytes{+a}: {==}
    case G.Compute{+a,+b,+c,+d}: {==}
    case G.Binary{+a,+b,+c}:
      %plugged(b,m,links,child) :
        {G.Binary{a,R.move(G.plug(b,links,child),m),R.move(G.plug(c,links,child),m)} == G.Binary{a,_,G.plug(R.move(c,m),links,R.move(child,m))} : G.Expr}
      %plugged(c,m,links,child) :
        {G.Binary{a,R.move(G.plug(b,links,child),m),R.move(G.plug(c,links,child),m)} == G.Binary{a,R.move(G.plug(b,links,child),m),_} : G.Expr}
      {==}
    case G.If{+a,+b,+c}:
      %plugged(a,m,links,child) :
        {G.If{R.move(G.plug(a,links,child),m),R.move(G.plug(b,links,child),m),R.move(G.plug(c,links,child),m)} == G.If{_,G.plug(R.move(b,m),links,R.move(child,m)),G.plug(R.move(c,m),links,R.move(child,m))} : G.Expr}
      %plugged(b,m,links,child) :
        {G.If{R.move(G.plug(a,links,child),m),R.move(G.plug(b,links,child),m),R.move(G.plug(c,links,child),m)} == G.If{R.move(G.plug(a,links,child),m),_,G.plug(R.move(c,m),links,R.move(child,m))} : G.Expr}
      %plugged(c,m,links,child) :
        {G.If{R.move(G.plug(a,links,child),m),R.move(G.plug(b,links,child),m),R.move(G.plug(c,links,child),m)} == G.If{R.move(G.plug(a,links,child),m),R.move(G.plug(b,links,child),m),_} : G.Expr}
      {==}
    case G.Let{+a,+b,+c}:
      %plugged(b,m,links,child) :
        {G.Let{R.name(R.slots(m),a),R.move(G.plug(b,links,child),m),R.move(G.plug(c,links,child),m)} == G.Let{R.name(R.slots(m),a),_,G.plug(R.move(c,m),links,R.move(child,m))} : G.Expr}
      %plugged(c,m,links,child) :
        {G.Let{R.name(R.slots(m),a),R.move(G.plug(b,links,child),m),R.move(G.plug(c,links,child),m)} == G.Let{R.name(R.slots(m),a),R.move(G.plug(b,links,child),m),_} : G.Expr}
      {==}
    case G.Return{+a}:
      %plugged(a,m,links,child) :
        {G.Return{R.move(G.plug(a,links,child),m)} == G.Return{_} : G.Expr}
      {==}
    case G.Block{+a}:
      %plugged(a,m,links,child) :
        {G.Block{R.move(G.plug(a,links,child),m)} == G.Block{_} : G.Expr}
      {==}
    case G.Share{+a}:
      %plugged(a,m,links,child) :
        {G.Share{R.move(G.plug(a,links,child),m)} == G.Share{_} : G.Expr}
      {==}

def descended(+n: Nat,+m: R.Moves,+links: Nat,+body: G.Expr) ->
  {R.move(G.descend(n,links,body),m) == G.descend(n,links,R.move(body,m)) : G.Expr}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      +child = G.descend(k,links,body)
      +goal : G.Expr = G.Block{G.plug(R.move(body,m),links,G.descend(k,links,R.move(body,m)))}
      %Equal.sym(G.Expr,R.move(G.plug(body,links,child),m),G.plug(R.move(body,m),links,R.move(child,m)),
        plugged(body,m,links,child)) : {G.Block{_} == goal : G.Expr}
      %descended(k,m,links,body) :
        {G.Block{G.plug(R.move(body,m),links,R.move(child,m))} == G.Block{G.plug(R.move(body,m),links,_)} : G.Expr}
      {==}

# Unrolling a loop introduces no slot beyond its own.
def Holds(b: Bool) -> Data:
  {b == True{} : Bool}

def walk_good(+n: Nat,+m: R.Names,+x: Nat,+a: G.Expr,+b: G.Expr,+d: G.Expr,+s: G.Expr,+t: G.Expr,
              +hx: Holds(R.bound(m,x)),+ha: Holds(R.good(a,m)),+hb: Holds(R.good(b,m)),+hd: Holds(R.good(d,m)),
              +hs: Holds(R.good(s,m)),+ht: Holds(R.good(t,m))) -> Holds(R.good(G.walk(n,x,a,b,d,s,t),m)):
  match n:
    case 0n: {==}
    case 1n+ +k:
      +rest = R.good(G.walk(k,x,a,b,d,s,t),m)
      both(R.good(a,m),Bool.and(Bool.and(R.good(b,m),Bool.and(R.good(d,m),Bool.and(R.bound(m,x),Bool.and(R.good(s,m),rest)))),R.good(t,m)),ha,both(Bool.and(R.good(b,m),Bool.and(R.good(d,m),Bool.and(R.bound(m,x),Bool.and(R.good(s,m),rest)))),R.good(t,m),both(R.good(b,m),Bool.and(R.good(d,m),Bool.and(R.bound(m,x),Bool.and(R.good(s,m),rest))),hb,both(R.good(d,m),Bool.and(R.bound(m,x),Bool.and(R.good(s,m),rest)),hd,both(R.bound(m,x),Bool.and(R.good(s,m),rest),hx,both(R.good(s,m),rest,hs,walk_good(k,m,x,a,b,d,s,t,hx,ha,hb,hd,hs,ht))))),ht))

def fold_good(+n: Nat,+m: R.Names,+o: Nat,+c: Nat,+a: Nat,+t: Nat,+g: G.Expr,+s: G.Expr,
              +ho: Holds(R.bound(m,o)),+hc: Holds(R.bound(m,c)),+ha: Holds(R.bound(m,a)),+ht: Holds(R.bound(m,t)),
              +hg: Holds(R.good(g,m)),+hs: Holds(R.good(s,m))) -> Holds(R.good(G.fold(n,o,c,a,t,g,s),m)):
  match n:
    case 0n: {==}
    case 1n+ +k:
      +rest = R.good(G.fold(k,o,c,a,t,g,s),m)
      both(R.good(g,m),Bool.and(Bool.and(R.bound(m,t),Bool.and(R.good(s,m),Bool.and(R.bound(m,c),Bool.and(R.known(m,t),Bool.and(R.bound(m,a),Bool.and(R.known(m,t),Bool.and(R.bound(m,o),Bool.and(R.known(m,t),rest)))))))),Bool.and(R.known(m,a),R.known(m,o))),hg,both(Bool.and(R.bound(m,t),Bool.and(R.good(s,m),Bool.and(R.bound(m,c),Bool.and(R.known(m,t),Bool.and(R.bound(m,a),Bool.and(R.known(m,t),Bool.and(R.bound(m,o),Bool.and(R.known(m,t),rest)))))))),Bool.and(R.known(m,a),R.known(m,o)),both(R.bound(m,t),Bool.and(R.good(s,m),Bool.and(R.bound(m,c),Bool.and(R.known(m,t),Bool.and(R.bound(m,a),Bool.and(R.known(m,t),Bool.and(R.bound(m,o),Bool.and(R.known(m,t),rest))))))),ht,both(R.good(s,m),Bool.and(R.bound(m,c),Bool.and(R.known(m,t),Bool.and(R.bound(m,a),Bool.and(R.known(m,t),Bool.and(R.bound(m,o),Bool.and(R.known(m,t),rest)))))),hs,both(R.bound(m,c),Bool.and(R.known(m,t),Bool.and(R.bound(m,a),Bool.and(R.known(m,t),Bool.and(R.bound(m,o),Bool.and(R.known(m,t),rest))))),hc,both(R.known(m,t),Bool.and(R.bound(m,a),Bool.and(R.known(m,t),Bool.and(R.bound(m,o),Bool.and(R.known(m,t),rest)))),U.left(R.known(m,t),R.fresh(m,t,R.name(m,t)),ht),both(R.bound(m,a),Bool.and(R.known(m,t),Bool.and(R.bound(m,o),Bool.and(R.known(m,t),rest))),ha,both(R.known(m,t),Bool.and(R.bound(m,o),Bool.and(R.known(m,t),rest)),U.left(R.known(m,t),R.fresh(m,t,R.name(m,t)),ht),both(R.bound(m,o),Bool.and(R.known(m,t),rest),ho,both(R.known(m,t),rest,U.left(R.known(m,t),R.fresh(m,t,R.name(m,t)),ht),fold_good(k,m,o,c,a,t,g,s,ho,hc,ha,ht,hg,hs))))))))),both(R.known(m,a),R.known(m,o),U.left(R.known(m,a),R.fresh(m,a,R.name(m,a)),ha),U.left(R.known(m,o),R.fresh(m,o,R.name(m,o)),ho))))

def short_good(+n: Nat,+m: R.Names,+o: Nat,+c: Nat,+a: Nat,+t: Nat,+g: G.Expr,+s: G.Expr,
              +ho: Holds(R.bound(m,o)),+hc: Holds(R.bound(m,c)),+ha: Holds(R.bound(m,a)),+ht: Holds(R.bound(m,t)),
              +hg: Holds(R.good(g,m)),+hs: Holds(R.good(s,m))) -> Holds(R.good(G.short_fold(n,o,c,a,t,g,s),m)):
  match n:
    case 0n: {==}
    case 1n+ +k:
      +rest = R.good(G.short_fold(k,o,c,a,t,g,s),m)
      both(R.good(g,m),Bool.and(Bool.and(R.bound(m,t),Bool.and(R.good(s,m),Bool.and(R.bound(m,c),Bool.and(R.known(m,t),Bool.and(R.bound(m,a),Bool.and(R.known(m,t),Bool.and(R.bound(m,o),Bool.and(R.known(m,t),Bool.and(R.known(m,a),Bool.and(Bool.and(R.known(m,a),R.known(m,o)),rest)))))))))),Bool.and(R.known(m,a),R.known(m,o))),hg,both(Bool.and(R.bound(m,t),Bool.and(R.good(s,m),Bool.and(R.bound(m,c),Bool.and(R.known(m,t),Bool.and(R.bound(m,a),Bool.and(R.known(m,t),Bool.and(R.bound(m,o),Bool.and(R.known(m,t),Bool.and(R.known(m,a),Bool.and(Bool.and(R.known(m,a),R.known(m,o)),rest)))))))))),Bool.and(R.known(m,a),R.known(m,o)),both(R.bound(m,t),Bool.and(R.good(s,m),Bool.and(R.bound(m,c),Bool.and(R.known(m,t),Bool.and(R.bound(m,a),Bool.and(R.known(m,t),Bool.and(R.bound(m,o),Bool.and(R.known(m,t),Bool.and(R.known(m,a),Bool.and(Bool.and(R.known(m,a),R.known(m,o)),rest))))))))),ht,both(R.good(s,m),Bool.and(R.bound(m,c),Bool.and(R.known(m,t),Bool.and(R.bound(m,a),Bool.and(R.known(m,t),Bool.and(R.bound(m,o),Bool.and(R.known(m,t),Bool.and(R.known(m,a),Bool.and(Bool.and(R.known(m,a),R.known(m,o)),rest)))))))),hs,both(R.bound(m,c),Bool.and(R.known(m,t),Bool.and(R.bound(m,a),Bool.and(R.known(m,t),Bool.and(R.bound(m,o),Bool.and(R.known(m,t),Bool.and(R.known(m,a),Bool.and(Bool.and(R.known(m,a),R.known(m,o)),rest))))))),hc,both(R.known(m,t),Bool.and(R.bound(m,a),Bool.and(R.known(m,t),Bool.and(R.bound(m,o),Bool.and(R.known(m,t),Bool.and(R.known(m,a),Bool.and(Bool.and(R.known(m,a),R.known(m,o)),rest)))))),U.left(R.known(m,t),R.fresh(m,t,R.name(m,t)),ht),both(R.bound(m,a),Bool.and(R.known(m,t),Bool.and(R.bound(m,o),Bool.and(R.known(m,t),Bool.and(R.known(m,a),Bool.and(Bool.and(R.known(m,a),R.known(m,o)),rest))))),ha,both(R.known(m,t),Bool.and(R.bound(m,o),Bool.and(R.known(m,t),Bool.and(R.known(m,a),Bool.and(Bool.and(R.known(m,a),R.known(m,o)),rest)))),U.left(R.known(m,t),R.fresh(m,t,R.name(m,t)),ht),both(R.bound(m,o),Bool.and(R.known(m,t),Bool.and(R.known(m,a),Bool.and(Bool.and(R.known(m,a),R.known(m,o)),rest))),ho,both(R.known(m,t),Bool.and(R.known(m,a),Bool.and(Bool.and(R.known(m,a),R.known(m,o)),rest)),U.left(R.known(m,t),R.fresh(m,t,R.name(m,t)),ht),both(R.known(m,a),Bool.and(Bool.and(R.known(m,a),R.known(m,o)),rest),U.left(R.known(m,a),R.fresh(m,a,R.name(m,a)),ha),both(Bool.and(R.known(m,a),R.known(m,o)),rest,both(R.known(m,a),R.known(m,o),U.left(R.known(m,a),R.fresh(m,a,R.name(m,a)),ha),U.left(R.known(m,o),R.fresh(m,o,R.name(m,o)),ho)),short_good(k,m,o,c,a,t,g,s,ho,hc,ha,ht,hg,hs))))))))))),both(R.known(m,a),R.known(m,o),U.left(R.known(m,a),R.fresh(m,a,R.name(m,a)),ha),U.left(R.known(m,o),R.fresh(m,o,R.name(m,o)),ho))))

def kept(+e: G.Expr,+m: R.Names,+links: Nat,+child: G.Expr,+ok: Holds(R.good(e,m)),+sub: Holds(R.good(child,m))) ->
  Holds(R.good(G.plug(e,links,child),m)):
  match e:
    case G.Abort{}: ok
    case G.Name{+a}: ok
    case G.Member{+a,+b}: ok
    case G.Update{+a,+b,+c}: ok
    case G.Boolean{+a}: ok
    case G.Constant{+a,+b}: ok
    case G.NamedPower{+a,+b}: ok
    case G.NamedLimit{+a,+b}: U.impossible(Holds(R.good(G.plug(G.NamedLimit{a,b},links,child),m)),ok)
    case G.NamedMagnitude{+a,+b}: U.impossible(Holds(R.good(G.plug(G.NamedMagnitude{a,b},links,child),m)),ok)
    case G.Literal32{+a}: ok
    case G.WidenUnsigned{+a,+b,+c}: ok
    case G.Magnitude{+a}: U.impossible(Holds(R.good(G.plug(G.Magnitude{a},links,child),m)),ok)
    case G.Integer{+a}: ok
    case G.Boundary{+a,+b}: ok
    case G.Power{+a}: ok
    case G.Length{+a}: ok
    case G.Index{+a,+b}: ok
    case G.Column{+a,+b}: ok
    case G.OpenTable{+a,+b,+c,+d}: U.impossible(Holds(R.good(G.plug(G.OpenTable{a,b,c,d},links,child),m)),ok)
    case G.Earlier{+a,+b,+c,+d}: U.impossible(Holds(R.good(G.plug(G.Earlier{a,b,c,d},links,child),m)),ok)
    case G.RowsWithin{+a,+b,+c,+d,+e,+f}: U.impossible(Holds(R.good(G.plug(G.RowsWithin{a,b,c,d,e,f},links,child),m)),ok)
    case G.Bitmap{+a,+b,+c,+d}: U.impossible(Holds(R.good(G.plug(G.Bitmap{a,b,c,d},links,child),m)),ok)
    case G.ValidViews{+a,+b,+c,+d,+e}: U.impossible(Holds(R.good(G.plug(G.ValidViews{a,b,c,d,e},links,child),m)),ok)
    case G.RankedLayout{+a,+b,+c,+d,+e}: ok
    case G.RankedRegion{+a,+b,+c,+d,+e,+f,+g,+h,+i}: ok
    case G.RankedClone{+a,+b,+c,+d,+e,+f,+g,+h,+i,+j,+k}: U.impossible(Holds(R.good(G.plug(G.RankedClone{a,b,c,d,e,f,g,h,i,j,k},links,child),m)),ok)
    case G.RankedTail{+a,+b,+c,+d,+e,+f,+g,+h,+i,+j,+l}: ok
    case G.RankedFrame{+a,+b,+c,+d,+e,+f,+g,+h,+i,+j,+l,+z}: ok
    case G.RankedStorage{+a,+b,+c,+d,+e,+f,+g,+h,+i}: ok
    case G.RankedImage{+a,+b,+c,+d,+e,+f}: ok
    case G.SearchVia{+a,+b,+c,+d,+e,+f,+g,+h,+i,+j}: U.impossible(Holds(R.good(G.plug(G.SearchVia{a,b,c,d,e,f,g,h,i,j},links,child),m)),ok)
    case G.Search{+a,+b,+c,+d,+e,+f,+g,+h}: U.impossible(Holds(R.good(G.plug(G.Search{a,b,c,d,e,f,g,h},links,child),m)),ok)
    case G.LinkedRows{+a,+b,+c,+d,+e,+f,+g,+h,+i}: U.impossible(Holds(R.good(G.plug(G.LinkedRows{a,b,c,d,e,f,g,h,i},links,child),m)),ok)
    case G.GuardedRows{+a,+b,+c,+d,+e,+f,+g,+h,+i,+j}: U.impossible(Holds(R.good(G.plug(G.GuardedRows{a,b,c,d,e,f,g,h,i,j},links,child),m)),ok)
    case G.Chain{+a,+b,+c,+d,+e,+f}: U.impossible(Holds(R.good(G.plug(G.Chain{a,b,c,d,e,f},links,child),m)),ok)
    case G.Follow{+a,+b,+c,+d,+e,+f}: U.impossible(Holds(R.good(G.plug(G.Follow{a,b,c,d,e,f},links,child),m)),ok)
    case G.Walk{+a,+b,+c,+d,+e,+f,+g,+h}: walk_good(links,m,c,G.plug(d,links,child),G.plug(e,links,child),G.plug(f,links,child),G.plug(g,links,child),G.plug(h,links,child),U.left(R.bound(m,c),Bool.and(R.good(d,m),Bool.and(R.good(e,m),Bool.and(R.good(f,m),Bool.and(R.good(g,m),R.good(h,m))))),ok),kept(d,m,links,child,U.left(R.good(d,m),Bool.and(R.good(e,m),Bool.and(R.good(f,m),Bool.and(R.good(g,m),R.good(h,m)))),U.right(R.bound(m,c),Bool.and(R.good(d,m),Bool.and(R.good(e,m),Bool.and(R.good(f,m),Bool.and(R.good(g,m),R.good(h,m))))),ok)),sub),kept(e,m,links,child,U.left(R.good(e,m),Bool.and(R.good(f,m),Bool.and(R.good(g,m),R.good(h,m))),U.right(R.good(d,m),Bool.and(R.good(e,m),Bool.and(R.good(f,m),Bool.and(R.good(g,m),R.good(h,m)))),U.right(R.bound(m,c),Bool.and(R.good(d,m),Bool.and(R.good(e,m),Bool.and(R.good(f,m),Bool.and(R.good(g,m),R.good(h,m))))),ok))),sub),kept(f,m,links,child,U.left(R.good(f,m),Bool.and(R.good(g,m),R.good(h,m)),U.right(R.good(e,m),Bool.and(R.good(f,m),Bool.and(R.good(g,m),R.good(h,m))),U.right(R.good(d,m),Bool.and(R.good(e,m),Bool.and(R.good(f,m),Bool.and(R.good(g,m),R.good(h,m)))),U.right(R.bound(m,c),Bool.and(R.good(d,m),Bool.and(R.good(e,m),Bool.and(R.good(f,m),Bool.and(R.good(g,m),R.good(h,m))))),ok)))),sub),kept(g,m,links,child,U.left(R.good(g,m),R.good(h,m),U.right(R.good(f,m),Bool.and(R.good(g,m),R.good(h,m)),U.right(R.good(e,m),Bool.and(R.good(f,m),Bool.and(R.good(g,m),R.good(h,m))),U.right(R.good(d,m),Bool.and(R.good(e,m),Bool.and(R.good(f,m),Bool.and(R.good(g,m),R.good(h,m)))),U.right(R.bound(m,c),Bool.and(R.good(d,m),Bool.and(R.good(e,m),Bool.and(R.good(f,m),Bool.and(R.good(g,m),R.good(h,m))))),ok))))),sub),kept(h,m,links,child,U.right(R.good(g,m),R.good(h,m),U.right(R.good(f,m),Bool.and(R.good(g,m),R.good(h,m)),U.right(R.good(e,m),Bool.and(R.good(f,m),Bool.and(R.good(g,m),R.good(h,m))),U.right(R.good(d,m),Bool.and(R.good(e,m),Bool.and(R.good(f,m),Bool.and(R.good(g,m),R.good(h,m)))),U.right(R.bound(m,c),Bool.and(R.good(d,m),Bool.and(R.good(e,m),Bool.and(R.good(f,m),Bool.and(R.good(g,m),R.good(h,m))))),ok))))),sub))
    case G.Span{+a,+b,+c,+d,+e}: U.impossible(Holds(R.good(G.plug(G.Span{a,b,c,d,e},links,child),m)),ok)
    case G.Endpoint{+a,+b}: U.impossible(Holds(R.good(G.plug(G.Endpoint{a,b},links,child),m)),ok)
    case G.Limit{+a,+b}: U.impossible(Holds(R.good(G.plug(G.Limit{a,b},links,child),m)),ok)
    case G.Slice{+a,+b}: U.impossible(Holds(R.good(G.plug(G.Slice{a,b},links,child),m)),ok)
    case G.While{+a,+b,+c,+d}: U.impossible(Holds(R.good(G.plug(G.While{a,b,c,d},links,child),m)),ok)
    case G.Advance{+a,+b}: U.impossible(Holds(R.good(G.plug(G.Advance{a,b},links,child),m)),ok)
    case G.EmptyBytes{}: U.impossible(Holds(R.good(G.plug(G.EmptyBytes{},links,child),m)),ok)
    case G.EmptyView{}: U.impossible(Holds(R.good(G.plug(G.EmptyView{},links,child),m)),ok)
    case G.Literal{+a}: U.impossible(Holds(R.good(G.plug(G.Literal{a},links,child),m)),ok)
    case G.Append{+a,+b}: U.impossible(Holds(R.good(G.plug(G.Append{a,b},links,child),m)),ok)
    case G.EmptyRow{}: U.impossible(Holds(R.good(G.plug(G.EmptyRow{},links,child),m)),ok)
    case G.NoRows{}: U.impossible(Holds(R.good(G.plug(G.NoRows{},links,child),m)),ok)
    case G.MaskWord{+a}: U.impossible(Holds(R.good(G.plug(G.MaskWord{a},links,child),m)),ok)
    case G.RowCell{+a,+b}: U.impossible(Holds(R.good(G.plug(G.RowCell{a,b},links,child),m)),ok)
    case G.EmptyFields{}: U.impossible(Holds(R.good(G.plug(G.EmptyFields{},links,child),m)),ok)
    case G.Fields{+i,+a,+b}: U.impossible(Holds(R.good(G.plug(G.Fields{i,a,b},links,child),m)),ok)
    case G.PushRow{+a,+b}: U.impossible(Holds(R.good(G.plug(G.PushRow{a,b},links,child),m)),ok)
    case G.Revise{+a,+b}: ok
    case G.Push{+a,+b}: U.impossible(Holds(R.good(G.plug(G.Push{a,b},links,child),m)),ok)
    case G.StoreByte{+a,+b}: U.impossible(Holds(R.good(G.plug(G.StoreByte{a,b},links,child),m)),ok)
    case G.Unsigned{+a}: U.impossible(Holds(R.good(G.plug(G.Unsigned{a},links,child),m)),ok)
    case G.Narrow{+a,+b}: ok
    case G.CheckedNarrow{+a,+b}: ok
    case G.Shr{+a,+b}: ok
    case G.SignedShr{+a,+b}: U.impossible(Holds(R.good(G.plug(G.SignedShr{a,b},links,child),m)),ok)
    case G.Loop{+a,+b,+c,+d}: U.impossible(Holds(R.good(G.plug(G.Loop{a,b,c,d},links,child),m)),ok)
    case G.RankedTree{+a,+b,+c,+d}: U.impossible(Holds(R.good(G.plug(G.RankedTree{a,b,c,d},links,child),m)),ok)
    case G.DepthTree{+a,+b,+c,+d}: U.impossible(Holds(R.good(G.plug(G.DepthTree{a,b,c,d},links,child),m)),ok)
    case G.Expanded{+a}: ok
    case G.Ranked{+a,+b,+c,+d}: U.impossible(Holds(R.good(G.plug(G.Ranked{a,b,c,d},links,child),m)),ok)
    case G.Recur{}: sub
    case G.ShortFold{+a,+b,+c,+d,+e,+f}: short_good(links,m,a,b,c,d,e,G.plug(f,links,child),U.left(R.bound(m,a),Bool.and(R.bound(m,b),Bool.and(R.bound(m,c),Bool.and(R.bound(m,d),Bool.and(R.good(e,m),R.good(f,m))))),ok),U.left(R.bound(m,b),Bool.and(R.bound(m,c),Bool.and(R.bound(m,d),Bool.and(R.good(e,m),R.good(f,m)))),U.right(R.bound(m,a),Bool.and(R.bound(m,b),Bool.and(R.bound(m,c),Bool.and(R.bound(m,d),Bool.and(R.good(e,m),R.good(f,m))))),ok)),U.left(R.bound(m,c),Bool.and(R.bound(m,d),Bool.and(R.good(e,m),R.good(f,m))),U.right(R.bound(m,b),Bool.and(R.bound(m,c),Bool.and(R.bound(m,d),Bool.and(R.good(e,m),R.good(f,m)))),U.right(R.bound(m,a),Bool.and(R.bound(m,b),Bool.and(R.bound(m,c),Bool.and(R.bound(m,d),Bool.and(R.good(e,m),R.good(f,m))))),ok))),U.left(R.bound(m,d),Bool.and(R.good(e,m),R.good(f,m)),U.right(R.bound(m,c),Bool.and(R.bound(m,d),Bool.and(R.good(e,m),R.good(f,m))),U.right(R.bound(m,b),Bool.and(R.bound(m,c),Bool.and(R.bound(m,d),Bool.and(R.good(e,m),R.good(f,m)))),U.right(R.bound(m,a),Bool.and(R.bound(m,b),Bool.and(R.bound(m,c),Bool.and(R.bound(m,d),Bool.and(R.good(e,m),R.good(f,m))))),ok)))),U.left(R.good(e,m),R.good(f,m),U.right(R.bound(m,d),Bool.and(R.good(e,m),R.good(f,m)),U.right(R.bound(m,c),Bool.and(R.bound(m,d),Bool.and(R.good(e,m),R.good(f,m))),U.right(R.bound(m,b),Bool.and(R.bound(m,c),Bool.and(R.bound(m,d),Bool.and(R.good(e,m),R.good(f,m)))),U.right(R.bound(m,a),Bool.and(R.bound(m,b),Bool.and(R.bound(m,c),Bool.and(R.bound(m,d),Bool.and(R.good(e,m),R.good(f,m))))),ok))))),kept(f,m,links,child,U.right(R.good(e,m),R.good(f,m),U.right(R.bound(m,d),Bool.and(R.good(e,m),R.good(f,m)),U.right(R.bound(m,c),Bool.and(R.bound(m,d),Bool.and(R.good(e,m),R.good(f,m))),U.right(R.bound(m,b),Bool.and(R.bound(m,c),Bool.and(R.bound(m,d),Bool.and(R.good(e,m),R.good(f,m)))),U.right(R.bound(m,a),Bool.and(R.bound(m,b),Bool.and(R.bound(m,c),Bool.and(R.bound(m,d),Bool.and(R.good(e,m),R.good(f,m))))),ok))))),sub))
    case G.Fold{+a,+b,+c,+d,+e,+f}: fold_good(links,m,a,b,c,d,e,G.plug(f,links,child),U.left(R.bound(m,a),Bool.and(R.bound(m,b),Bool.and(R.bound(m,c),Bool.and(R.bound(m,d),Bool.and(R.good(e,m),R.good(f,m))))),ok),U.left(R.bound(m,b),Bool.and(R.bound(m,c),Bool.and(R.bound(m,d),Bool.and(R.good(e,m),R.good(f,m)))),U.right(R.bound(m,a),Bool.and(R.bound(m,b),Bool.and(R.bound(m,c),Bool.and(R.bound(m,d),Bool.and(R.good(e,m),R.good(f,m))))),ok)),U.left(R.bound(m,c),Bool.and(R.bound(m,d),Bool.and(R.good(e,m),R.good(f,m))),U.right(R.bound(m,b),Bool.and(R.bound(m,c),Bool.and(R.bound(m,d),Bool.and(R.good(e,m),R.good(f,m)))),U.right(R.bound(m,a),Bool.and(R.bound(m,b),Bool.and(R.bound(m,c),Bool.and(R.bound(m,d),Bool.and(R.good(e,m),R.good(f,m))))),ok))),U.left(R.bound(m,d),Bool.and(R.good(e,m),R.good(f,m)),U.right(R.bound(m,c),Bool.and(R.bound(m,d),Bool.and(R.good(e,m),R.good(f,m))),U.right(R.bound(m,b),Bool.and(R.bound(m,c),Bool.and(R.bound(m,d),Bool.and(R.good(e,m),R.good(f,m)))),U.right(R.bound(m,a),Bool.and(R.bound(m,b),Bool.and(R.bound(m,c),Bool.and(R.bound(m,d),Bool.and(R.good(e,m),R.good(f,m))))),ok)))),U.left(R.good(e,m),R.good(f,m),U.right(R.bound(m,d),Bool.and(R.good(e,m),R.good(f,m)),U.right(R.bound(m,c),Bool.and(R.bound(m,d),Bool.and(R.good(e,m),R.good(f,m))),U.right(R.bound(m,b),Bool.and(R.bound(m,c),Bool.and(R.bound(m,d),Bool.and(R.good(e,m),R.good(f,m)))),U.right(R.bound(m,a),Bool.and(R.bound(m,b),Bool.and(R.bound(m,c),Bool.and(R.bound(m,d),Bool.and(R.good(e,m),R.good(f,m))))),ok))))),kept(f,m,links,child,U.right(R.good(e,m),R.good(f,m),U.right(R.bound(m,d),Bool.and(R.good(e,m),R.good(f,m)),U.right(R.bound(m,c),Bool.and(R.bound(m,d),Bool.and(R.good(e,m),R.good(f,m))),U.right(R.bound(m,b),Bool.and(R.bound(m,c),Bool.and(R.bound(m,d),Bool.and(R.good(e,m),R.good(f,m)))),U.right(R.bound(m,a),Bool.and(R.bound(m,b),Bool.and(R.bound(m,c),Bool.and(R.bound(m,d),Bool.and(R.good(e,m),R.good(f,m))))),ok))))),sub))
    case G.ScratchByte{+a,+b}: U.impossible(Holds(R.good(G.plug(G.ScratchByte{a,b},links,child),m)),ok)
    case G.CursorPrefix{+a}: U.impossible(Holds(R.good(G.plug(G.CursorPrefix{a},links,child),m)),ok)
    case G.ZeroBytes{+a}: U.impossible(Holds(R.good(G.plug(G.ZeroBytes{a},links,child),m)),ok)
    case G.AsSlice{+a}: U.impossible(Holds(R.good(G.plug(G.AsSlice{a},links,child),m)),ok)
    case G.Part{+a}: U.impossible(Holds(R.good(G.plug(G.Part{a},links,child),m)),ok)
    case G.CursorSuffix{+a,+b}: U.impossible(Holds(R.good(G.plug(G.CursorSuffix{a,b},links,child),m)),ok)
    case G.SignedText{+a}: U.impossible(Holds(R.good(G.plug(G.SignedText{a},links,child),m)),ok)
    case G.SliceGroups{+a,+b,+c,+d}: U.impossible(Holds(R.good(G.plug(G.SliceGroups{a,b,c,d},links,child),m)),ok)
    case G.GrowScalar{+a,+b}: U.impossible(Holds(R.good(G.plug(G.GrowScalar{a,b},links,child),m)),ok)
    case G.GrowRecord{+a,+b,+c}: U.impossible(Holds(R.good(G.plug(G.GrowRecord{a,b,c},links,child),m)),ok)
    case G.GrowThrough{+a,+b,+c}: U.impossible(Holds(R.good(G.plug(G.GrowThrough{a,b,c},links,child),m)),ok)
    case G.Each{+a,+b,+c,+d,+e,+f}: U.impossible(Holds(R.good(G.plug(G.Each{a,b,c,d,e,f},links,child),m)),ok)
    case G.Step{+a,+b,+c,+d}: U.impossible(Holds(R.good(G.plug(G.Step{a,b,c,d},links,child),m)),ok)
    case G.Pair{+a,+b}: both(R.good(G.plug(a,links,child),m),R.good(G.plug(b,links,child),m),kept(a,m,links,child,U.left(R.good(a,m),R.good(b,m),ok),sub),kept(b,m,links,child,U.right(R.good(a,m),R.good(b,m),ok),sub))
    case G.First{+a}: ok
    case G.Second{+a}: ok
    case G.From32{+a}: U.impossible(Holds(R.good(G.plug(G.From32{a},links,child),m)),ok)
    case G.Ctz64{+a}: U.impossible(Holds(R.good(G.plug(G.Ctz64{a},links,child),m)),ok)
    case G.From64{+a}: U.impossible(Holds(R.good(G.plug(G.From64{a},links,child),m)),ok)
    case G.To32{+a}: U.impossible(Holds(R.good(G.plug(G.To32{a},links,child),m)),ok)
    case G.To64{+a}: U.impossible(Holds(R.good(G.plug(G.To64{a},links,child),m)),ok)
    case G.Demote{+a}: U.impossible(Holds(R.good(G.plug(G.Demote{a},links,child),m)),ok)
    case G.Promote{+a}: U.impossible(Holds(R.good(G.plug(G.Promote{a},links,child),m)),ok)
    case G.Ordered{+a}: U.impossible(Holds(R.good(G.plug(G.Ordered{a},links,child),m)),ok)
    case G.WrapI8{+a}: U.impossible(Holds(R.good(G.plug(G.WrapI8{a},links,child),m)),ok)
    case G.WrapI16{+a}: U.impossible(Holds(R.good(G.plug(G.WrapI16{a},links,child),m)),ok)
    case G.Widen16{+a}: U.impossible(Holds(R.good(G.plug(G.Widen16{a},links,child),m)),ok)
    case G.Cast32{+a}: ok
    case G.Widen32{+a}: ok
    case G.CheckedSigned{+a,+b}: U.impossible(Holds(R.good(G.plug(G.CheckedSigned{a,b},links,child),m)),ok)
    case G.Reinterpret{+a,+b}: U.impossible(Holds(R.good(G.plug(G.Reinterpret{a,b},links,child),m)),ok)
    case G.Call{+a,+b}: kept(b,m,links,child,ok,sub)
    case G.CastU64{+a}: U.impossible(Holds(R.good(G.plug(G.CastU64{a},links,child),m)),ok)
    case G.WrapU64{+a}: U.impossible(Holds(R.good(G.plug(G.WrapU64{a},links,child),m)),ok)
    case G.Not{+a}: kept(a,m,links,child,ok,sub)
    case G.Compute32{+a,+b,+c}: U.impossible(Holds(R.good(G.plug(G.Compute32{a,b,c},links,child),m)),ok)
    case G.Below{+a,+b,+c,+d,+e}: U.impossible(Holds(R.good(G.plug(G.Below{a,b,c,d,e},links,child),m)),ok)
    case G.ChildLists{+a,+b,+c,+d,+e}: U.impossible(Holds(R.good(G.plug(G.ChildLists{a,b,c,d,e},links,child),m)),ok)
    case G.ShortCells{+a,+b,+c}: U.impossible(Holds(R.good(G.plug(G.ShortCells{a,b,c},links,child),m)),ok)
    case G.Negatives{+a,+b,+c}: U.impossible(Holds(R.good(G.plug(G.Negatives{a,b,c},links,child),m)),ok)
    case G.SingleCells{+a,+b}: U.impossible(Holds(R.good(G.plug(G.SingleCells{a,b},links,child),m)),ok)
    case G.Reaches{+a,+b,+c,+d,+e,+f}: U.impossible(Holds(R.good(G.plug(G.Reaches{a,b,c,d,e,f},links,child),m)),ok)
    case G.Ends{+a,+b,+c,+d}: U.impossible(Holds(R.good(G.plug(G.Ends{a,b,c,d},links,child),m)),ok)
    case G.Tours{+a,+b,+c,+d,+e}: U.impossible(Holds(R.good(G.plug(G.Tours{a,b,c,d,e},links,child),m)),ok)
    case G.VisitsTwo{+a,+b,+c,+d,+e,+f,+g}: U.impossible(Holds(R.good(G.plug(G.VisitsTwo{a,b,c,d,e,f,g},links,child),m)),ok)
    case G.ValidRuns{+a,+b,+c,+d,+e}: U.impossible(Holds(R.good(G.plug(G.ValidRuns{a,b,c,d,e},links,child),m)),ok)
    case G.RankedPrefix{+a,+b,+c,+d,+e,+f}: U.impossible(Holds(R.good(G.plug(G.RankedPrefix{a,b,c,d,e,f},links,child),m)),ok)
    case G.Trail{+a,+b,+c,+d,+e,+f,+g}: U.impossible(Holds(R.good(G.plug(G.Trail{a,b,c,d,e,f,g},links,child),m)),ok)
    case G.Known{+a,+b,+c}: U.impossible(Holds(R.good(G.plug(G.Known{a,b,c},links,child),m)),ok)
    case G.Passes{+a,+b,+c,+d,+e,+f,+g}: U.impossible(Holds(R.good(G.plug(G.Passes{a,b,c,d,e,f,g},links,child),m)),ok)
    case G.Across{+a,+b}: U.impossible(Holds(R.good(G.plug(G.Across{a,b},links,child),m)),ok)
    case G.Resize{+a,+b}: U.impossible(Holds(R.good(G.plug(G.Resize{a,b},links,child),m)),ok)
    case G.Fit{+a,+b}: U.impossible(Holds(R.good(G.plug(G.Fit{a,b},links,child),m)),ok)
    case G.Clear{+a}: U.impossible(Holds(R.good(G.plug(G.Clear{a},links,child),m)),ok)
    case G.DropRow{+a}: U.impossible(Holds(R.good(G.plug(G.DropRow{a},links,child),m)),ok)
    case G.Linked{+a,+b}: U.impossible(Holds(R.good(G.plug(G.Linked{a,b},links,child),m)),ok)
    case G.Deep{+a,+b,+c,+d}: U.impossible(Holds(R.good(G.plug(G.Deep{a,b,c,d},links,child),m)),ok)
    case G.Rounds{+a,+b}: U.impossible(Holds(R.good(G.plug(G.Rounds{a,b},links,child),m)),ok)
    case G.Limited{+a,+b,+c}: U.impossible(Holds(R.good(G.plug(G.Limited{a,b,c},links,child),m)),ok)
    case G.LimitedRows{+a,+b,+c}: U.impossible(Holds(R.good(G.plug(G.LimitedRows{a,b,c},links,child),m)),ok)
    case G.Relay{+a,+b,+c,+d,+e,+f,+g}: U.impossible(Holds(R.good(G.plug(G.Relay{a,b,c,d,e,f,g},links,child),m)),ok)
    case G.Settle{+a}: U.impossible(Holds(R.good(G.plug(G.Settle{a},links,child),m)),ok)
    case G.Widen8{+a}: U.impossible(Holds(R.good(G.plug(G.Widen8{a},links,child),m)),ok)
    case G.CastInt{+a,+b}: U.impossible(Holds(R.good(G.plug(G.CastInt{a,b},links,child),m)),ok)
    case G.FloatBytes{+a}: U.impossible(Holds(R.good(G.plug(G.FloatBytes{a},links,child),m)),ok)
    case G.Compute{+a,+b,+c,+d}: ok
    case G.Binary{+a,+b,+c}: both(R.good(G.plug(b,links,child),m),R.good(G.plug(c,links,child),m),kept(b,m,links,child,U.left(R.good(b,m),R.good(c,m),ok),sub),kept(c,m,links,child,U.right(R.good(b,m),R.good(c,m),ok),sub))
    case G.If{+a,+b,+c}: both(R.good(G.plug(a,links,child),m),Bool.and(R.good(G.plug(b,links,child),m),R.good(G.plug(c,links,child),m)),kept(a,m,links,child,U.left(R.good(a,m),Bool.and(R.good(b,m),R.good(c,m)),ok),sub),both(R.good(G.plug(b,links,child),m),R.good(G.plug(c,links,child),m),kept(b,m,links,child,U.left(R.good(b,m),R.good(c,m),U.right(R.good(a,m),Bool.and(R.good(b,m),R.good(c,m)),ok)),sub),kept(c,m,links,child,U.right(R.good(b,m),R.good(c,m),U.right(R.good(a,m),Bool.and(R.good(b,m),R.good(c,m)),ok)),sub)))
    case G.Let{+a,+b,+c}: both(R.bound(m,a),Bool.and(R.good(G.plug(b,links,child),m),R.good(G.plug(c,links,child),m)),U.left(R.bound(m,a),Bool.and(R.good(b,m),R.good(c,m)),ok),both(R.good(G.plug(b,links,child),m),R.good(G.plug(c,links,child),m),kept(b,m,links,child,U.left(R.good(b,m),R.good(c,m),U.right(R.bound(m,a),Bool.and(R.good(b,m),R.good(c,m)),ok)),sub),kept(c,m,links,child,U.right(R.good(b,m),R.good(c,m),U.right(R.bound(m,a),Bool.and(R.good(b,m),R.good(c,m)),ok)),sub)))
    case G.Return{+a}: kept(a,m,links,child,ok,sub)
    case G.Block{+a}: kept(a,m,links,child,ok,sub)
    case G.Share{+a}: kept(a,m,links,child,ok,sub)

def ranked(+n: Nat,+m: R.Names,+links: Nat,+body: G.Expr,+ok: Holds(R.good(body,m))) ->
  Holds(R.good(G.descend(n,links,body),m)):
  match n:
    case 0n: {==}
    case 1n+ +k: kept(body,m,links,G.descend(k,links,body),ok,ranked(k,m,links,body,ok))

# A recursive query at its caller's slots behaves as it does at its own.
def query(+n: Nat,+links: Nat,+body: G.Expr,+m: R.Moves,+new: G.Env,+old: G.Env,+p: S.Policy,
          +ok: {R.good(body,R.slots(m)) == True{} : Bool},+rel: R.Same(R.slots(m),new,old)) ->
  {G.execute(G.descend(n,links,R.move(body,m)),new,p) == G.execute(G.descend(n,links,body),old,p) : S.Value}:
  %descended(n,m,links,body) : {G.execute(_,new,p) == G.execute(G.descend(n,links,body),old,p) : S.Value}
  X.same(G.descend(n,links,body),m,new,old,p,ranked(n,R.slots(m),links,body,ok),rel)
