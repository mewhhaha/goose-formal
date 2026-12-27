import Base
import ./Goose.bend as G
import ./Rename.bend as R
import ./RenameSlots.bend as Q
import ./Semantics.bend as S
import ./SizeTotal.bend as U

# Both forms of a binding have one meaning, so their choice is immaterial.
def staged(+t: Bool,+u: Bool,+v: S.Value,+m: R.Moves,+a: Nat,+rest: G.Expr,+new: G.Env,+old: G.Env,+p: S.Policy,
           same: {G.execute(R.move(rest,m),G.Bind{R.name(R.slots(m),a),v,new},p) == G.execute(rest,G.Bind{a,v,old},p) : S.Value}) ->
  {S.stage(t,v,+w => G.execute(R.move(rest,m),G.Bind{R.name(R.slots(m),a),w,new},p)) ==
   S.stage(u,v,+w => G.execute(rest,G.Bind{a,w,old},p)) : S.Value}:
  match t u v:
    case _ _ S.Fault{}: {==}
    case True{} True{} S.Good{w}: same
    case True{} False{} S.Good{w}: same
    case False{} True{} S.Good{w}: same
    case False{} False{} S.Good{w}: same

def refuse(e: G.Expr,m: R.Moves,new: G.Env,old: G.Env,p: S.Policy,bad: {False{} == True{} : Bool}) ->
  {G.execute(R.move(e,m),new,p) == G.execute(e,old,p) : S.Value}:
  U.impossible({G.execute(R.move(e,m),new,p) == G.execute(e,old,p) : S.Value},bad)

# Moving every slot of a tree, and what the slots hold, changes no result.
def same(+e: G.Expr,+m: R.Moves,+new: G.Env,+old: G.Env,+p: S.Policy,+ok: {R.good(e,R.slots(m)) == True{} : Bool},
         +rel: R.Same(R.slots(m),new,old)) -> {G.execute(R.move(e,m),new,p) == G.execute(e,old,p) : S.Value}:
  match e:
    case G.Name{+x}:
      %Q.read(R.slots(m),x,new,old,ok,rel) :
        {G.lookup(new,R.name(R.slots(m),x)) == _ : S.Value}
      {==}
    case G.Member{+x,+k}:
      %Q.read(R.slots(m),x,new,old,ok,rel) :
        {S.member(G.lookup(new,R.name(R.slots(m),x)), k) == S.member(_, k) : S.Value}
      {==}
    case G.Update{+x,+k,+v}:
      %same(v,m,new,old,p,U.right(R.known(R.slots(m),x),R.good(v,R.slots(m)),ok),rel) :
        {S.update(G.execute(R.move(v,m),new,p), G.lookup(new,R.name(R.slots(m),x)), k) == S.update(_, G.lookup(old,x), k) : S.Value}
      %Q.read(R.slots(m),x,new,old,U.left(R.known(R.slots(m),x),R.good(v,R.slots(m)),ok),rel) :
        {S.update(G.execute(R.move(v,m),new,p), G.lookup(new,R.name(R.slots(m),x)), k) == S.update(G.execute(R.move(v,m),new,p), _, k) : S.Value}
      {==}
    case G.Constant{+t,+v}: {==}
    case G.NamedPower{+t,+k}: {==}
    case G.Integer{+v}: {==}
    case G.Boolean{+b}: {==}
    case G.Boundary{+b,+k}: {==}
    case G.Power{+k}: {==}
    case G.Literal32{+xs}: {==}
    case G.Abort{}: {==}
    case G.Recur{}: {==}
    case G.Length{+x}:
      %same(x,m,new,old,p,ok,rel) :
        {S.length(G.execute(R.move(x,m),new,p)) == S.length(_) : S.Value}
      {==}
    case G.Index{+x,+y}:
      %same(x,m,new,old,p,U.left(R.good(x,R.slots(m)),R.good(y,R.slots(m)),ok),rel) :
        {S.apply(~S.index, G.execute(R.move(x,m),new,p), G.execute(R.move(y,m),new,p)) == S.apply(~S.index, _, G.execute(y,old,p)) : S.Value}
      %same(y,m,new,old,p,U.right(R.good(x,R.slots(m)),R.good(y,R.slots(m)),ok),rel) :
        {S.apply(~S.index, G.execute(R.move(x,m),new,p), G.execute(R.move(y,m),new,p)) == S.apply(~S.index, G.execute(R.move(x,m),new,p), _) : S.Value}
      {==}
    case G.Column{+x,+y}:
      %same(x,m,new,old,p,U.left(R.good(x,R.slots(m)),R.good(y,R.slots(m)),ok),rel) :
        {S.apply(~S.column, G.execute(R.move(x,m),new,p), G.execute(R.move(y,m),new,p)) == S.apply(~S.column, _, G.execute(y,old,p)) : S.Value}
      %same(y,m,new,old,p,U.right(R.good(x,R.slots(m)),R.good(y,R.slots(m)),ok),rel) :
        {S.apply(~S.column, G.execute(R.move(x,m),new,p), G.execute(R.move(y,m),new,p)) == S.apply(~S.column, G.execute(R.move(x,m),new,p), _) : S.Value}
      {==}
    case G.RankedLayout{+r,+t,+n,+k,+s}:
      %Q.read(R.slots(m),r,new,old,U.left(R.known(R.slots(m),r),R.known(R.slots(m),k),ok),rel) :
        {S.ranked_layout(s,S.member(G.lookup(new,R.name(R.slots(m),r)),n),S.member(G.lookup(new,R.name(R.slots(m),r)),t),G.lookup(new,R.name(R.slots(m),k))) == S.ranked_layout(s,S.member(_,n),S.member(_,t),G.lookup(old,k)) : S.Value}
      %Q.read(R.slots(m),k,new,old,U.right(R.known(R.slots(m),r),R.known(R.slots(m),k),ok),rel) :
        {S.ranked_layout(s,S.member(G.lookup(new,R.name(R.slots(m),r)),n),S.member(G.lookup(new,R.name(R.slots(m),r)),t),G.lookup(new,R.name(R.slots(m),k))) == S.ranked_layout(s,S.member(G.lookup(new,R.name(R.slots(m),r)),n),S.member(G.lookup(new,R.name(R.slots(m),r)),t),_) : S.Value}
      {==}
    case G.RankedRegion{+r,+t,+n,+k,+s,+a,+u,+f,+w}:
      %Q.read(R.slots(m),r,new,old,U.left(R.known(R.slots(m),r),R.known(R.slots(m),k),ok),rel) :
        {S.region_entry(s,a,u,f,w,S.member(G.lookup(new,R.name(R.slots(m),r)),n),S.member(G.lookup(new,R.name(R.slots(m),r)),t),G.lookup(new,R.name(R.slots(m),k))) == S.region_entry(s,a,u,f,w,S.member(_,n),S.member(_,t),G.lookup(old,k)) : S.Value}
      %Q.read(R.slots(m),k,new,old,U.right(R.known(R.slots(m),r),R.known(R.slots(m),k),ok),rel) :
        {S.region_entry(s,a,u,f,w,S.member(G.lookup(new,R.name(R.slots(m),r)),n),S.member(G.lookup(new,R.name(R.slots(m),r)),t),G.lookup(new,R.name(R.slots(m),k))) == S.region_entry(s,a,u,f,w,S.member(G.lookup(new,R.name(R.slots(m),r)),n),S.member(G.lookup(new,R.name(R.slots(m),r)),t),_) : S.Value}
      {==}
    case G.RankedTail{+r,+t,+n,+k,+s,+a,+u,+f,+w,+c,+l}:
      %Q.read(R.slots(m),r,new,old,U.left(R.known(R.slots(m),r),R.known(R.slots(m),k),ok),rel) :
        {S.ranked_tail(s,a,u,f,w,c,l,S.member(G.lookup(new,R.name(R.slots(m),r)),n),S.member(G.lookup(new,R.name(R.slots(m),r)),t),G.lookup(new,R.name(R.slots(m),k))) == S.ranked_tail(s,a,u,f,w,c,l,S.member(_,n),S.member(_,t),G.lookup(old,k)) : S.Value}
      %Q.read(R.slots(m),k,new,old,U.right(R.known(R.slots(m),r),R.known(R.slots(m),k),ok),rel) :
        {S.ranked_tail(s,a,u,f,w,c,l,S.member(G.lookup(new,R.name(R.slots(m),r)),n),S.member(G.lookup(new,R.name(R.slots(m),r)),t),G.lookup(new,R.name(R.slots(m),k))) == S.ranked_tail(s,a,u,f,w,c,l,S.member(G.lookup(new,R.name(R.slots(m),r)),n),S.member(G.lookup(new,R.name(R.slots(m),r)),t),_) : S.Value}
      {==}
    case G.RankedFrame{+r,+t,+n,+k,+s,+a,+u,+f,+w,+c,+l,+z}:
      %Q.read(R.slots(m),r,new,old,U.left(R.known(R.slots(m),r),R.known(R.slots(m),k),ok),rel) :
        {S.ranked_frame(s,a,u,f,w,c,l,z,S.member(G.lookup(new,R.name(R.slots(m),r)),n),S.member(G.lookup(new,R.name(R.slots(m),r)),t),G.lookup(new,R.name(R.slots(m),k))) == S.ranked_frame(s,a,u,f,w,c,l,z,S.member(_,n),S.member(_,t),G.lookup(old,k)) : S.Value}
      %Q.read(R.slots(m),k,new,old,U.right(R.known(R.slots(m),r),R.known(R.slots(m),k),ok),rel) :
        {S.ranked_frame(s,a,u,f,w,c,l,z,S.member(G.lookup(new,R.name(R.slots(m),r)),n),S.member(G.lookup(new,R.name(R.slots(m),r)),t),G.lookup(new,R.name(R.slots(m),k))) == S.ranked_frame(s,a,u,f,w,c,l,z,S.member(G.lookup(new,R.name(R.slots(m),r)),n),S.member(G.lookup(new,R.name(R.slots(m),r)),t),_) : S.Value}
      {==}
    case G.RankedStorage{+r,+t,+n,+k,+s,+a,+u,+f,+w}:
      %Q.read(R.slots(m),r,new,old,U.left(R.known(R.slots(m),r),R.known(R.slots(m),k),ok),rel) :
        {S.ranked_storage(s,a,u,f,w,S.member(G.lookup(new,R.name(R.slots(m),r)),n),S.member(G.lookup(new,R.name(R.slots(m),r)),t),G.lookup(new,R.name(R.slots(m),k))) == S.ranked_storage(s,a,u,f,w,S.member(_,n),S.member(_,t),G.lookup(old,k)) : S.Value}
      %Q.read(R.slots(m),k,new,old,U.right(R.known(R.slots(m),r),R.known(R.slots(m),k),ok),rel) :
        {S.ranked_storage(s,a,u,f,w,S.member(G.lookup(new,R.name(R.slots(m),r)),n),S.member(G.lookup(new,R.name(R.slots(m),r)),t),G.lookup(new,R.name(R.slots(m),k))) == S.ranked_storage(s,a,u,f,w,S.member(G.lookup(new,R.name(R.slots(m),r)),n),S.member(G.lookup(new,R.name(R.slots(m),r)),t),_) : S.Value}
      {==}
    case G.RankedImage{+r,+t,+n,+k,+s,+a}:
      %Q.read(R.slots(m),r,new,old,U.left(R.known(R.slots(m),r),R.known(R.slots(m),k),ok),rel) :
        {S.ranked_image(s,a,S.member(G.lookup(new,R.name(R.slots(m),r)),n),S.member(G.lookup(new,R.name(R.slots(m),r)),t),G.lookup(new,R.name(R.slots(m),k))) == S.ranked_image(s,a,S.member(_,n),S.member(_,t),G.lookup(old,k)) : S.Value}
      %Q.read(R.slots(m),k,new,old,U.right(R.known(R.slots(m),r),R.known(R.slots(m),k),ok),rel) :
        {S.ranked_image(s,a,S.member(G.lookup(new,R.name(R.slots(m),r)),n),S.member(G.lookup(new,R.name(R.slots(m),r)),t),G.lookup(new,R.name(R.slots(m),k))) == S.ranked_image(s,a,S.member(G.lookup(new,R.name(R.slots(m),r)),n),S.member(G.lookup(new,R.name(R.slots(m),r)),t),_) : S.Value}
      {==}
    case G.Walk{+r,+f,+c,+a,+b,+d,+s,+t}: {==}
    case G.Revise{+x,+y}:
      %same(x,m,new,old,p,U.left(R.good(x,R.slots(m)),R.good(y,R.slots(m)),ok),rel) :
        {S.apply(~S.revise, G.execute(R.move(x,m),new,p), G.execute(R.move(y,m),new,p)) == S.apply(~S.revise, _, G.execute(y,old,p)) : S.Value}
      %same(y,m,new,old,p,U.right(R.good(x,R.slots(m)),R.good(y,R.slots(m)),ok),rel) :
        {S.apply(~S.revise, G.execute(R.move(x,m),new,p), G.execute(R.move(y,m),new,p)) == S.apply(~S.revise, G.execute(R.move(x,m),new,p), _) : S.Value}
      {==}
    case G.Narrow{+w,+x}:
      %same(x,m,new,old,p,ok,rel) :
        {S.apply(~S.narrow, S.word(w), G.execute(R.move(x,m),new,p)) == S.apply(~S.narrow, S.word(w), _) : S.Value}
      {==}
    case G.CheckedNarrow{+w,+x}:
      %same(x,m,new,old,p,ok,rel) :
        {S.convert_unsigned(Nat.is_eq(w,32n),p,w,G.execute(R.move(x,m),new,p)) == S.convert_unsigned(Nat.is_eq(w,32n),p,w,_) : S.Value}
      {==}
    case G.WidenUnsigned{+a,+b,+x}:
      %same(x,m,new,old,p,ok,rel) :
        {S.widen_unsigned(G.execute(R.move(x,m),new,p)) == S.widen_unsigned(_) : S.Value}
      {==}
    case G.Shr{+x,+y}:
      %same(x,m,new,old,p,U.left(R.good(x,R.slots(m)),R.good(y,R.slots(m)),ok),rel) :
        {S.apply(~S.shr, G.execute(R.move(x,m),new,p), G.execute(R.move(y,m),new,p)) == S.apply(~S.shr, _, G.execute(y,old,p)) : S.Value}
      %same(y,m,new,old,p,U.right(R.good(x,R.slots(m)),R.good(y,R.slots(m)),ok),rel) :
        {S.apply(~S.shr, G.execute(R.move(x,m),new,p), G.execute(R.move(y,m),new,p)) == S.apply(~S.shr, G.execute(R.move(x,m),new,p), _) : S.Value}
      {==}
    case G.Cast32{+x}:
      %same(x,m,new,old,p,ok,rel) :
        {S.cast32(p,G.execute(R.move(x,m),new,p)) == S.cast32(p,_) : S.Value}
      {==}
    case G.Widen32{+x}:
      %same(x,m,new,old,p,ok,rel) :
        {S.widen32(G.execute(R.move(x,m),new,p)) == S.widen32(_) : S.Value}
      {==}
    case G.Not{+x}:
      %same(x,m,new,old,p,ok,rel) :
        {S.invert(G.execute(R.move(x,m),new,p)) == S.invert(_) : S.Value}
      {==}
    case G.Compute{+op,+check,+x,+y}:
      %same(x,m,new,old,p,U.left(R.good(x,R.slots(m)),R.good(y,R.slots(m)),ok),rel) :
        {S.calculate(op, check, p, G.execute(R.move(x,m),new,p), G.execute(R.move(y,m),new,p)) == S.calculate(op, check, p, _, G.execute(y,old,p)) : S.Value}
      %same(y,m,new,old,p,U.right(R.good(x,R.slots(m)),R.good(y,R.slots(m)),ok),rel) :
        {S.calculate(op, check, p, G.execute(R.move(x,m),new,p), G.execute(R.move(y,m),new,p)) == S.calculate(op, check, p, G.execute(R.move(x,m),new,p), _) : S.Value}
      {==}
    case G.Binary{+op,+x,+y}:
      %same(x,m,new,old,p,U.left(R.good(x,R.slots(m)),R.good(y,R.slots(m)),ok),rel) :
        {S.binary(op, p, G.execute(R.move(x,m),new,p), G.execute(R.move(y,m),new,p)) == S.binary(op, p, _, G.execute(y,old,p)) : S.Value}
      %same(y,m,new,old,p,U.right(R.good(x,R.slots(m)),R.good(y,R.slots(m)),ok),rel) :
        {S.binary(op, p, G.execute(R.move(x,m),new,p), G.execute(R.move(y,m),new,p)) == S.binary(op, p, G.execute(R.move(x,m),new,p), _) : S.Value}
      {==}
    case G.Pair{+x,+y}:
      %same(x,m,new,old,p,U.left(R.good(x,R.slots(m)),R.good(y,R.slots(m)),ok),rel) :
        {S.apply(~S.pair, G.execute(R.move(x,m),new,p), G.execute(R.move(y,m),new,p)) == S.apply(~S.pair, _, G.execute(y,old,p)) : S.Value}
      %same(y,m,new,old,p,U.right(R.good(x,R.slots(m)),R.good(y,R.slots(m)),ok),rel) :
        {S.apply(~S.pair, G.execute(R.move(x,m),new,p), G.execute(R.move(y,m),new,p)) == S.apply(~S.pair, G.execute(R.move(x,m),new,p), _) : S.Value}
      {==}
    case G.First{+x}:
      %same(x,m,new,old,p,ok,rel) :
        {S.first(G.execute(R.move(x,m),new,p)) == S.first(_) : S.Value}
      {==}
    case G.Second{+x}:
      %same(x,m,new,old,p,ok,rel) :
        {S.second(G.execute(R.move(x,m),new,p)) == S.second(_) : S.Value}
      {==}
    case G.If{+c,+y,+n}:
      %same(c,m,new,old,p,U.left(R.good(c,R.slots(m)),Bool.and(R.good(y,R.slots(m)),R.good(n,R.slots(m))),ok),rel) :
        {S.choose(G.execute(R.move(c,m),new,p), G.execute(R.move(y,m),new,p), G.execute(R.move(n,m),new,p)) == S.choose(_, G.execute(y,old,p), G.execute(n,old,p)) : S.Value}
      %same(y,m,new,old,p,U.left(R.good(y,R.slots(m)),R.good(n,R.slots(m)),U.right(R.good(c,R.slots(m)),Bool.and(R.good(y,R.slots(m)),R.good(n,R.slots(m))),ok)),rel) :
        {S.choose(G.execute(R.move(c,m),new,p), G.execute(R.move(y,m),new,p), G.execute(R.move(n,m),new,p)) == S.choose(G.execute(R.move(c,m),new,p), _, G.execute(n,old,p)) : S.Value}
      %same(n,m,new,old,p,U.right(R.good(y,R.slots(m)),R.good(n,R.slots(m)),U.right(R.good(c,R.slots(m)),Bool.and(R.good(y,R.slots(m)),R.good(n,R.slots(m))),ok)),rel) :
        {S.choose(G.execute(R.move(c,m),new,p), G.execute(R.move(y,m),new,p), G.execute(R.move(n,m),new,p)) == S.choose(G.execute(R.move(c,m),new,p), G.execute(R.move(y,m),new,p), _) : S.Value}
      {==}
    case G.Return{+x}:
      %same(x,m,new,old,p,ok,rel) :
        {G.execute(R.move(x,m),new,p) == _ : S.Value}
      {==}
    case G.Block{+x}:
      %same(x,m,new,old,p,ok,rel) :
        {G.execute(R.move(x,m),new,p) == _ : S.Value}
      {==}
    case G.Share{+x}:
      %same(x,m,new,old,p,ok,rel) :
        {G.execute(R.move(x,m),new,p) == _ : S.Value}
      {==}
    case G.Call{+i,+x}:
      %same(x,m,new,old,p,ok,rel) :
        {G.execute(R.move(x,m),new,p) == _ : S.Value}
      {==}
    case G.Expanded{+x}:
      %same(x,m,new,old,p,ok,rel) :
        {G.execute(R.move(x,m),new,p) == _ : S.Value}
      {==}
    case G.ShortFold{+o,+c,+a,+t,+g,+s}: {==}
    case G.Fold{+o,+c,+a,+t,+g,+s}: {==}
    case G.Let{+a,+x,+rest}:
      +s = R.slots(m)
      +b = R.name(s,a)
      +v = G.execute(R.move(x,m),new,p)
      +t = G.replaces(b,R.move(x,m))
      +u = G.replaces(a,x)
      +more = Bool.and(R.good(x,s),R.good(rest,s))
      +hold = U.left(R.bound(s,a),more,ok)
      +inner = U.right(R.bound(s,a),more,ok)
      +one = U.left(R.good(x,s),R.good(rest,s),inner)
      +goal = S.stage(t,v,+w => G.execute(R.move(rest,m),G.Bind{b,w,new},p))
      %same(x,m,new,old,p,one,rel) : {goal == S.stage(u,_,+w => G.execute(rest,G.Bind{a,w,old},p)) : S.Value}
      staged(t,u,v,m,a,rest,new,old,p,same(rest,m,G.Bind{b,v,new},G.Bind{a,v,old},p,U.right(R.good(x,s),R.good(rest,s),inner),
        Q.bind(s,a,v,new,old,hold,rel)))
    case G.NamedLimit{+a,+b}: refuse(G.NamedLimit{a,b},m,new,old,p,ok)
    case G.NamedMagnitude{+a,+b}: refuse(G.NamedMagnitude{a,b},m,new,old,p,ok)
    case G.Magnitude{+a}: refuse(G.Magnitude{a},m,new,old,p,ok)
    case G.OpenTable{+a,+b,+c,+d}: refuse(G.OpenTable{a,b,c,d},m,new,old,p,ok)
    case G.Earlier{+a,+b,+c,+d}: refuse(G.Earlier{a,b,c,d},m,new,old,p,ok)
    case G.RowsWithin{+a,+b,+c,+d,+e,+f}: refuse(G.RowsWithin{a,b,c,d,e,f},m,new,old,p,ok)
    case G.Bitmap{+a,+b,+c,+d}: refuse(G.Bitmap{a,b,c,d},m,new,old,p,ok)
    case G.ValidViews{+a,+b,+c,+d,+e}: refuse(G.ValidViews{a,b,c,d,e},m,new,old,p,ok)
    case G.RankedClone{+a,+b,+c,+d,+e,+f,+g,+h,+i,+j,+k}: refuse(G.RankedClone{a,b,c,d,e,f,g,h,i,j,k},m,new,old,p,ok)
    case G.SearchVia{+a,+b,+c,+d,+e,+f,+g,+h,+i,+j}: refuse(G.SearchVia{a,b,c,d,e,f,g,h,i,j},m,new,old,p,ok)
    case G.Search{+a,+b,+c,+d,+e,+f,+g,+h}: refuse(G.Search{a,b,c,d,e,f,g,h},m,new,old,p,ok)
    case G.LinkedRows{+a,+b,+c,+d,+e,+f,+g,+h,+i}: refuse(G.LinkedRows{a,b,c,d,e,f,g,h,i},m,new,old,p,ok)
    case G.GuardedRows{+a,+b,+c,+d,+e,+f,+g,+h,+i,+j}: refuse(G.GuardedRows{a,b,c,d,e,f,g,h,i,j},m,new,old,p,ok)
    case G.Chain{+a,+b,+c,+d,+e,+f}: refuse(G.Chain{a,b,c,d,e,f},m,new,old,p,ok)
    case G.Follow{+a,+b,+c,+d,+e,+f}: refuse(G.Follow{a,b,c,d,e,f},m,new,old,p,ok)
    case G.Span{+a,+b,+c,+d,+e}: refuse(G.Span{a,b,c,d,e},m,new,old,p,ok)
    case G.Endpoint{+a,+b}: refuse(G.Endpoint{a,b},m,new,old,p,ok)
    case G.Limit{+a,+b}: refuse(G.Limit{a,b},m,new,old,p,ok)
    case G.Slice{+a,+b}: refuse(G.Slice{a,b},m,new,old,p,ok)
    case G.While{+a,+b,+c,+d}: refuse(G.While{a,b,c,d},m,new,old,p,ok)
    case G.Advance{+a,+b}: refuse(G.Advance{a,b},m,new,old,p,ok)
    case G.EmptyBytes{}: refuse(G.EmptyBytes{},m,new,old,p,ok)
    case G.EmptyView{}: refuse(G.EmptyView{},m,new,old,p,ok)
    case G.Literal{+a}: refuse(G.Literal{a},m,new,old,p,ok)
    case G.Append{+a,+b}: refuse(G.Append{a,b},m,new,old,p,ok)
    case G.EmptyRow{}: refuse(G.EmptyRow{},m,new,old,p,ok)
    case G.NoRows{}: refuse(G.NoRows{},m,new,old,p,ok)
    case G.MaskWord{+a}: refuse(G.MaskWord{a},m,new,old,p,ok)
    case G.RowCell{+a,+b}: refuse(G.RowCell{a,b},m,new,old,p,ok)
    case G.EmptyFields{}: refuse(G.EmptyFields{},m,new,old,p,ok)
    case G.Fields{+i,+a,+b}: refuse(G.Fields{i,a,b},m,new,old,p,ok)
    case G.PushRow{+a,+b}: refuse(G.PushRow{a,b},m,new,old,p,ok)
    case G.Push{+a,+b}: refuse(G.Push{a,b},m,new,old,p,ok)
    case G.StoreByte{+a,+b}: refuse(G.StoreByte{a,b},m,new,old,p,ok)
    case G.Unsigned{+a}: refuse(G.Unsigned{a},m,new,old,p,ok)
    case G.SignedShr{+a,+b}: refuse(G.SignedShr{a,b},m,new,old,p,ok)
    case G.Loop{+a,+b,+c,+d}: refuse(G.Loop{a,b,c,d},m,new,old,p,ok)
    case G.RankedTree{+a,+b,+c,+d}: refuse(G.RankedTree{a,b,c,d},m,new,old,p,ok)
    case G.DepthTree{+a,+b,+c,+d}: refuse(G.DepthTree{a,b,c,d},m,new,old,p,ok)
    case G.Ranked{+a,+b,+c,+d}: refuse(G.Ranked{a,b,c,d},m,new,old,p,ok)
    case G.ScratchByte{+a,+b}: refuse(G.ScratchByte{a,b},m,new,old,p,ok)
    case G.CursorPrefix{+a}: refuse(G.CursorPrefix{a},m,new,old,p,ok)
    case G.ZeroBytes{+a}: refuse(G.ZeroBytes{a},m,new,old,p,ok)
    case G.AsSlice{+a}: refuse(G.AsSlice{a},m,new,old,p,ok)
    case G.Part{+a}: refuse(G.Part{a},m,new,old,p,ok)
    case G.CursorSuffix{+a,+b}: refuse(G.CursorSuffix{a,b},m,new,old,p,ok)
    case G.SignedText{+a}: refuse(G.SignedText{a},m,new,old,p,ok)
    case G.SliceGroups{+a,+b,+c,+d}: refuse(G.SliceGroups{a,b,c,d},m,new,old,p,ok)
    case G.GrowScalar{+a,+b}: refuse(G.GrowScalar{a,b},m,new,old,p,ok)
    case G.GrowRecord{+a,+b,+c}: refuse(G.GrowRecord{a,b,c},m,new,old,p,ok)
    case G.GrowThrough{+a,+b,+c}: refuse(G.GrowThrough{a,b,c},m,new,old,p,ok)
    case G.Each{+a,+b,+c,+d,+e,+f}: refuse(G.Each{a,b,c,d,e,f},m,new,old,p,ok)
    case G.Step{+a,+b,+c,+d}: refuse(G.Step{a,b,c,d},m,new,old,p,ok)
    case G.From32{+a}: refuse(G.From32{a},m,new,old,p,ok)
    case G.Ctz64{+a}: refuse(G.Ctz64{a},m,new,old,p,ok)
    case G.From64{+a}: refuse(G.From64{a},m,new,old,p,ok)
    case G.To32{+a}: refuse(G.To32{a},m,new,old,p,ok)
    case G.To64{+a}: refuse(G.To64{a},m,new,old,p,ok)
    case G.Demote{+a}: refuse(G.Demote{a},m,new,old,p,ok)
    case G.Promote{+a}: refuse(G.Promote{a},m,new,old,p,ok)
    case G.Ordered{+a}: refuse(G.Ordered{a},m,new,old,p,ok)
    case G.WrapI8{+a}: refuse(G.WrapI8{a},m,new,old,p,ok)
    case G.WrapI16{+a}: refuse(G.WrapI16{a},m,new,old,p,ok)
    case G.Widen16{+a}: refuse(G.Widen16{a},m,new,old,p,ok)
    case G.CheckedSigned{+a,+b}: refuse(G.CheckedSigned{a,b},m,new,old,p,ok)
    case G.Reinterpret{+a,+b}: refuse(G.Reinterpret{a,b},m,new,old,p,ok)
    case G.CastU64{+a}: refuse(G.CastU64{a},m,new,old,p,ok)
    case G.WrapU64{+a}: refuse(G.WrapU64{a},m,new,old,p,ok)
    case G.Compute32{+a,+b,+c}: refuse(G.Compute32{a,b,c},m,new,old,p,ok)
    case G.Below{+a,+b,+c,+d,+e}: refuse(G.Below{a,b,c,d,e},m,new,old,p,ok)
    case G.ChildLists{+a,+b,+c,+d,+e}: refuse(G.ChildLists{a,b,c,d,e},m,new,old,p,ok)
    case G.ShortCells{+a,+b,+c}: refuse(G.ShortCells{a,b,c},m,new,old,p,ok)
    case G.Negatives{+a,+b,+c}: refuse(G.Negatives{a,b,c},m,new,old,p,ok)
    case G.SingleCells{+a,+b}: refuse(G.SingleCells{a,b},m,new,old,p,ok)
    case G.Reaches{+a,+b,+c,+d,+e,+f}: refuse(G.Reaches{a,b,c,d,e,f},m,new,old,p,ok)
    case G.Ends{+a,+b,+c,+d}: refuse(G.Ends{a,b,c,d},m,new,old,p,ok)
    case G.Tours{+a,+b,+c,+d,+e}: refuse(G.Tours{a,b,c,d,e},m,new,old,p,ok)
    case G.VisitsTwo{+a,+b,+c,+d,+e,+f,+g}: refuse(G.VisitsTwo{a,b,c,d,e,f,g},m,new,old,p,ok)
    case G.ValidRuns{+a,+b,+c,+d,+e}: refuse(G.ValidRuns{a,b,c,d,e},m,new,old,p,ok)
    case G.RankedPrefix{+a,+b,+c,+d,+e,+f}: refuse(G.RankedPrefix{a,b,c,d,e,f},m,new,old,p,ok)
    case G.Trail{+a,+b,+c,+d,+e,+f,+g}: refuse(G.Trail{a,b,c,d,e,f,g},m,new,old,p,ok)
    case G.Known{+a,+b,+c}: refuse(G.Known{a,b,c},m,new,old,p,ok)
    case G.Passes{+a,+b,+c,+d,+e,+f,+g}: refuse(G.Passes{a,b,c,d,e,f,g},m,new,old,p,ok)
    case G.Across{+a,+b}: refuse(G.Across{a,b},m,new,old,p,ok)
    case G.Resize{+a,+b}: refuse(G.Resize{a,b},m,new,old,p,ok)
    case G.Fit{+a,+b}: refuse(G.Fit{a,b},m,new,old,p,ok)
    case G.Clear{+a}: refuse(G.Clear{a},m,new,old,p,ok)
    case G.DropRow{+a}: refuse(G.DropRow{a},m,new,old,p,ok)
    case G.Linked{+a,+b}: refuse(G.Linked{a,b},m,new,old,p,ok)
    case G.Deep{+a,+b,+c,+d}: refuse(G.Deep{a,b,c,d},m,new,old,p,ok)
    case G.Rounds{+a,+b}: refuse(G.Rounds{a,b},m,new,old,p,ok)
    case G.Limited{+a,+b,+c}: refuse(G.Limited{a,b,c},m,new,old,p,ok)
    case G.LimitedRows{+a,+b,+c}: refuse(G.LimitedRows{a,b,c},m,new,old,p,ok)
    case G.Relay{+a,+b,+c,+d,+e,+f,+g}: refuse(G.Relay{a,b,c,d,e,f,g},m,new,old,p,ok)
    case G.Settle{+a}: refuse(G.Settle{a},m,new,old,p,ok)
    case G.Widen8{+a}: refuse(G.Widen8{a},m,new,old,p,ok)
    case G.CastInt{+a,+b}: refuse(G.CastInt{a,b},m,new,old,p,ok)
    case G.FloatBytes{+a}: refuse(G.FloatBytes{a},m,new,old,p,ok)
