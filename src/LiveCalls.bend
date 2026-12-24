import Base
import ./LiveCell.bend as V
import ./LiveFields.bend as A
import ./LiveSource.bend as L
import ./LiveState.bend as D
import ./LiveSteps.bend as K
import ./LiveUpdate.bend as U
import ./PairWrites.bend as P
import ./RowPush.bend as R
import ./Semantics.bend as S

# life_set_live marks its cell and its root in two other functions, which have
# entry conditions of their own. Here both conditions are checked where the
# update makes the calls. The final state is still the same, so neither check
# fails. Each statement on the way to the calls repeats its form in
# LiveSource, LiveSteps and LiveUpdate with the checked calls below it.

# A callee's body behind its entry condition.
def allowed(+p: S.Policy, +xs: S.Value, +i: S.Value) -> S.Value:
  S.binary(S.And{},p,S.binary(S.Lt{},p,i,S.length(xs)),S.binary(S.Eq{},p,S.widen32(S.apply(~S.narrow,S.word(32n),i)),i))

def leave_src(+p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  S.seq(v,S.seq(S.widen32(L.read(v,7n,x,2n)),S.choose(allowed(p,S.member(v,1n),S.widen32(L.read(v,7n,x,2n))),L.root_src(p,v,x,y,r,S.widen32(L.read(v,7n,x,2n)),b,q,h),S.Fault{})))

def cell_src(+p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  S.chain(S.seq(v,S.seq(x,S.choose(allowed(p,S.member(v,7n),x),S.choose(S.binary(S.And{},p,S.binary(S.And{},p,S.binary(S.And{},p,S.invert(S.member(v,143n)),L.at_root(p,v,x)), S.invert(S.binary(S.Ne{},p,L.read(v,7n,x,14n),S.word(0n)))),S.binary(S.Ne{},p,L.read(v,7n,x,5n),L.read(v,7n,x,4n))),L.flagged_src(p,v,x,y,r,w,b,q,h),v),S.Fault{}))),+v => leave_src(p,v,x,y,r,w,b,q,h))

def publish_src(+p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  L.publish_step(cell_src,p,v,x,y,r,w,b,q,h)

def island_src(+p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  L.island_step(publish_src,p,v,x,y,r,w,b,q,h)

def grow_src(+p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  L.grow_step(island_src,p,v,x,y,r,w,b,q,h)

def nearby_src(+p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  L.nearby_step(grow_src,L.set215_src,p,v,x,y,r,w,b,q,h)

def set89_src(+p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  L.set89_step(nearby_src,p,v,x,y,r,w,b,q,h)

def held_up_src(+p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  L.held_up_step(set89_src,p,v,x,y,r,w,b,q,h)

def set86_src(+p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  L.set86_step(held_up_src,p,v,x,y,r,w,b,q,h)

def sides_src(+p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  L.sides_step(L.clear85_src,set86_src,p,v,x,y,r,w,b,q,h)

def fit_src(+p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  L.fit_step(sides_src,p,v,x,y,r,w,b,q,h)

def assign_src(+p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  L.assign_step(fit_src,p,v,x,y,r,w,b,q,h)

def tick_src(+p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  L.tick_step(assign_src,p,v,x,y,r,w,b,q,h)

def visible_src(+p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  L.visible_step(tick_src,p,v,x,y,r,w,b,q,h)

def shared_src(+p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  L.shared_step(L.globals_src,visible_src,p,v,x,y,r,w,b,q,h)

def keyed_src(+p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  L.keyed_step(shared_src,p,v,x,y,r,w,b,q,h)

def worked_src(+p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  L.worked_step(keyed_src,p,v,x,y,r,w,b,q,h)

def guard_src(+p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  L.guard_step(worked_src,p,v,x,y,r,w,b,q,h)

def and_true(+a: Bool) -> {S.bit(a) == S.binary(S.And{},S.Exact{},S.bit(a),S.bit(True{})) : S.Value}:
  match a:
    case True{}: {==}
    case False{}: {==}

def allowed_both(+a: Bool, +b: Bool, +two: K.On(b)) -> {S.bit(a) == S.binary(S.And{},S.Exact{},S.bit(a),S.bit(b)) : S.Value}:
  %Equal.sym(Bool,b,True{},two) : {S.bit(a) == S.binary(S.And{},S.Exact{},S.bit(a),S.bit(_)) : S.Value}
  and_true(a)

def allowed_in(+xs: List<&2,List<&2,Nat>>, +i: Nat, +one: K.In(i,xs), +two: K.On(K.small(i))) ->
  {S.bit(True{}) == allowed(S.Exact{},S.table(xs),S.word(i)) : S.Value}:
  %one : {S.bit(_) == allowed(S.Exact{},S.table(xs),S.word(i)) : S.Value}
  allowed_both(Nat.is_lt(i,S.rows(xs)),K.small(i),two)

def leave_with(k: @+p:S.Policy -> @+v:S.Value -> @+x:S.Value -> @+y:S.Value -> @+r:S.Value -> @+w:S.Value -> @+b:S.Value -> @+q:S.Value -> @+h:S.Value -> S.Value, +v: S.Atom, +i: S.Atom, +x: S.Value, +y: S.Value, +r: S.Value, +b: S.Value, +q: S.Value, +h: S.Value, +end: S.Value, +n: S.Value, +t: S.Value,
               +is_t: {S.Good{v} == t : S.Value}, +is_n: {S.Good{i} == n : S.Value}, +here: {n == S.widen32(L.read(t,7n,x,2n)) : S.Value},
               +yes: {S.bit(True{}) == allowed(S.Exact{},S.member(t,1n),n) : S.Value},
               +rest: {end == k(S.Exact{},t,x,y,r,n,b,q,h) : S.Value}) ->
  {end == S.seq(t,S.seq(S.widen32(L.read(t,7n,x,2n)),S.choose(allowed(S.Exact{},S.member(t,1n),S.widen32(L.read(t,7n,x,2n))),k(S.Exact{},t,x,y,r,S.widen32(L.read(t,7n,x,2n)),b,q,h),S.Fault{}))) : S.Value}:
  %is_t : {end == S.seq(_,S.seq(S.widen32(L.read(t,7n,x,2n)),S.choose(allowed(S.Exact{},S.member(t,1n),S.widen32(L.read(t,7n,x,2n))),k(S.Exact{},t,x,y,r,S.widen32(L.read(t,7n,x,2n)),b,q,h),S.Fault{}))) : S.Value}
  %here : {end == S.seq(_,S.choose(allowed(S.Exact{},S.member(t,1n),_),k(S.Exact{},t,x,y,r,_,b,q,h),S.Fault{})) : S.Value}
  %is_n : {end == S.seq(_,S.choose(allowed(S.Exact{},S.member(t,1n),n),k(S.Exact{},t,x,y,r,n,b,q,h),S.Fault{})) : S.Value}
  %yes : {end == S.choose(_,k(S.Exact{},t,x,y,r,n,b,q,h),S.Fault{}) : S.Value}
  rest

def leave_is(+v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) ->
  {S.seq(v,S.seq(S.widen32(L.read(v,7n,x,2n)),S.choose(allowed(S.Exact{},S.member(v,1n),S.widen32(L.read(v,7n,x,2n))),L.root_src(S.Exact{},v,x,y,r,S.widen32(L.read(v,7n,x,2n)),b,q,h),S.Fault{}))) == leave_src(S.Exact{},v,x,y,r,w,b,q,h) : S.Value}: {==}

def root_allowed(+c: D.Fixed, +l: D.Life, +i: Nat, +ok: K.In(i,D.roots(l)), +fit: K.On(K.small(i))) ->
  {S.bit(True{}) == allowed(S.Exact{},S.member(K.state(c,l),1n),S.word(i)) : S.Value}:
  %A.get_roots(c,l) : {S.bit(True{}) == allowed(S.Exact{},_,S.word(i)) : S.Value}
  allowed_in(D.roots(l),i,ok,fit)

def parent_there(+c: D.Fixed, +l: D.Life, +x: Nat, +inside: K.In(x,D.cells(l))) ->
  {S.word(D.wide(D.at(D.cells(l),x,2n))) == S.widen32(L.read(K.state(c,l),7n,S.word(x),2n)) : S.Value}:
  %A.read_cells(c,l,x,2n,inside) : {S.word(D.wide(D.at(D.cells(l),x,2n))) == S.widen32(_) : S.Value}
  {==}

def parent(+c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +quiet: {S.bit(False{}) == S.member(K.state(c,l),143n) : S.Value}, +inside: K.In(x,D.cells(l)),
           +ok: K.In(D.wide(D.at(D.cells(l),x,2n)),D.roots(l)), +fit: K.On(K.small(D.wide(D.at(D.cells(l),x,2n))))) ->
  {K.state(c,D.pick(D.dirty_root(l,D.wide(D.at(D.cells(l),x,2n))),D.root_marked(l,D.wide(D.at(D.cells(l),x,2n))),l)) == leave_src(S.Exact{},K.state(c,l),S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(P.group(x)),S.word(V.mask(x)),S.word(V.mask(P.group(x))),S.bit(D.holder(c,x))) : S.Value}:
  +i = D.wide(D.at(D.cells(l),x,2n))
  %leave_is(K.state(c,l),S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(P.group(x)),S.word(V.mask(x)),S.word(V.mask(P.group(x))),S.bit(D.holder(c,x))) : {K.state(c,D.pick(D.dirty_root(l,i),D.root_marked(l,i),l)) == _ : S.Value}
  leave_with(L.root_src,D.record(c,l),S.Word{i},S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(V.mask(x)),S.word(V.mask(P.group(x))),S.bit(D.holder(c,x)),K.state(c,D.pick(D.dirty_root(l,i),D.root_marked(l,i),l)),S.word(i),K.state(c,l),{==},{==},
    parent_there(c,l,x,inside),root_allowed(c,l,i,ok,fit),K.rooted_or_not(c,l,x,on,i,quiet,ok,fit))

def marked_root(+c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +q: K.Quiet(c), +inside: K.In(x,D.cells(l)), +ok: K.Root(l,x)) ->
  {K.state(c,D.pick(D.dirty_root(l,K.root_of(l,x)),D.root_marked(l,K.root_of(l,x)),l)) == leave_src(S.Exact{},K.state(c,l),S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(P.group(x)),S.word(V.mask(x)),S.word(V.mask(P.group(x))),S.bit(D.holder(c,x))) : S.Value}:
  +a = Nat.is_lt(K.root_of(l,x),S.rows(D.roots(l)))
  +b = K.small(K.root_of(l,x))
  parent(c,l,x,on,K.silent(c,l,q),inside,K.first_of(a,b,ok),K.second_of(a,b,ok))

def then_leave(v: S.Value, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool) -> S.Value:
  S.chain(v,+v => leave_src(S.Exact{},v,S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(P.group(x)),S.word(V.mask(x)),S.word(V.mask(P.group(x))),S.bit(D.holder(c,x))))

def cell_allowed(+c: D.Fixed, +l: D.Life, +x: Nat, +inside: K.In(x,D.cells(l)), +fit: K.On(K.small(x))) ->
  {S.bit(True{}) == allowed(S.Exact{},S.member(K.state(c,l),7n),S.word(x)) : S.Value}:
  %A.get_cells(c,l) : {S.bit(True{}) == allowed(S.Exact{},_,S.word(x)) : S.Value}
  allowed_in(D.cells(l),x,inside,fit)

def cell_is(+c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool) ->
  {then_leave(S.choose(allowed(S.Exact{},S.member(K.state(c,l),7n),S.word(x)),S.choose(K.cell_test(S.member(K.state(c,l),143n),L.read(K.state(c,l),7n,S.word(x),1n),L.read(K.state(c,l),7n,S.word(x),14n),L.read(K.state(c,l),7n,S.word(x),5n),L.read(K.state(c,l),7n,S.word(x),4n)),L.flagged_src(S.Exact{},K.state(c,l),S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(P.group(x)),S.word(V.mask(x)),S.word(V.mask(P.group(x))),S.bit(D.holder(c,x))),K.state(c,l)),S.Fault{}),c,l,x,on) == cell_src(S.Exact{},K.state(c,l),S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(P.group(x)),S.word(V.mask(x)),S.word(V.mask(P.group(x))),S.bit(D.holder(c,x))) : S.Value}: {==}

def flagged_or_not(+c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +quiet: {S.bit(False{}) == S.member(K.state(c,l),143n) : S.Value}, +inside: K.In(x,D.cells(l)), +zero: K.On(D.outermost(l,x)), +fit: K.On(K.small(x))) ->
  {then_leave(K.state(c,D.pick(D.dirty_cell(l,x),D.cell_marked(l,x),l)),c,l,x,on) == cell_src(S.Exact{},K.state(c,l),S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(P.group(x)),S.word(V.mask(x)),S.word(V.mask(P.group(x))),S.bit(D.holder(c,x))) : S.Value}:
  +b = D.dirty_cell(l,x)
  +new : S.Value = then_leave(K.state(c,D.pick(b,D.cell_marked(l,x),l)),c,l,x,on)
  %cell_is(c,l,x,on) : {new == _ : S.Value}
  %cell_allowed(c,l,x,inside,fit) : {new == then_leave(S.choose(_,S.choose(K.cell_test(S.member(K.state(c,l),143n),L.read(K.state(c,l),7n,S.word(x),1n),L.read(K.state(c,l),7n,S.word(x),14n),L.read(K.state(c,l),7n,S.word(x),5n),L.read(K.state(c,l),7n,S.word(x),4n)),L.flagged_src(S.Exact{},K.state(c,l),S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(P.group(x)),S.word(V.mask(x)),S.word(V.mask(P.group(x))),S.bit(D.holder(c,x))),K.state(c,l)),S.Fault{}),c,l,x,on) : S.Value}
  %K.cell_asked(c,l,x,quiet,inside,zero) : {new == then_leave(S.choose(_,L.flagged_src(S.Exact{},K.state(c,l),S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(P.group(x)),S.word(V.mask(x)),S.word(V.mask(P.group(x))),S.bit(D.holder(c,x))),K.state(c,l)),c,l,x,on) : S.Value}
  %K.flagged(c,l,x,on,inside,fit) : {new == then_leave(S.choose(S.bit(b),_,K.state(c,l)),c,l,x,on) : S.Value}
  %A.settle(c,b,D.cell_marked(l,x),l) : {new == then_leave(_,c,l,x,on) : S.Value}
  {==}

def either_cell(+c: D.Fixed, +b: Bool, +new: D.Life, +old: D.Life, +x: Nat, +on: Bool,
                yes: {K.state(c,K.after_cell(new,x)) == leave_src(S.Exact{},K.state(c,new),S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(P.group(x)),S.word(V.mask(x)),S.word(V.mask(P.group(x))),S.bit(D.holder(c,x))) : S.Value},
                no: {K.state(c,K.after_cell(old,x)) == leave_src(S.Exact{},K.state(c,old),S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(P.group(x)),S.word(V.mask(x)),S.word(V.mask(P.group(x))),S.bit(D.holder(c,x))) : S.Value}) ->
  {K.state(c,K.after_cell(D.pick(b,new,old),x)) == then_leave(K.state(c,D.pick(b,new,old)),c,old,x,on) : S.Value}:
  match b:
    case True{}: yes
    case False{}: no

def both_marked(+c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +q: K.Quiet(c), +inside: K.In(x,D.cells(l)), +zero: K.On(D.outermost(l,x)), +fit: K.On(K.small(x)), +ok: K.Root(l,x)) ->
  {K.state(c,D.marked_both(l,x)) == cell_src(S.Exact{},K.state(c,l),S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(P.group(x)),S.word(V.mask(x)),S.word(V.mask(P.group(x))),S.bit(D.holder(c,x))) : S.Value}:
  +t = D.cell_marked(l,x)
  %flagged_or_not(c,l,x,on,K.silent(c,l,q),inside,zero,fit) : {K.state(c,D.marked_both(l,x)) == _ : S.Value}
  either_cell(c,D.dirty_cell(l,x),t,l,x,on,
    marked_root(c,t,x,on,q,K.rows_kept(l,x,inside),K.root_kept(l,x,ok)),marked_root(c,l,x,on,q,inside,ok))

def publish(+c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +q: K.Quiet(c), +inside: K.In(x,D.cells(l)), +fit: K.On(K.small(x)), +ok: K.Root(l,x), +next: K.Next(D.epoch(l))) ->
  {K.state(c,D.pick(D.outermost(l,x),D.marked_both(D.with_epoch(l,D.more(D.epoch(l))),x),l)) == publish_src(S.Exact{},K.state(c,l),S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(P.group(x)),S.word(V.mask(x)),S.word(V.mask(P.group(x))),S.bit(D.holder(c,x))) : S.Value}:
  match l:
    case D.Life{+roots,+cells,+frames,+clock,+globals,+bits,+words,+holding,+groups,+live,+grown,+epoch,+local,+nearby,+dirty,+marked,+slots,+mutated}:
      +l : D.Life = D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}
      +t : D.Life = D.with_epoch(l,D.more(epoch))
      +z = D.outermost(l,x)
      %K.in_frame_zero(c,l,x,inside) : {K.state(c,D.pick(z,D.marked_both(t,x),l)) == S.choose(_,S.bind(L.more(S.Exact{},K.state(c,l),130n),+v => cell_src(S.Exact{},v,S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(P.group(x)),S.word(V.mask(x)),S.word(V.mask(P.group(x))),S.bit(D.holder(c,x)))),K.state(c,l)) : S.Value}
      %A.more_epoch(c,l,next) : {K.state(c,D.pick(z,D.marked_both(t,x),l)) == S.choose(S.bit(z),S.bind(_,+v => cell_src(S.Exact{},v,S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(P.group(x)),S.word(V.mask(x)),S.word(V.mask(P.group(x))),S.bit(D.holder(c,x)))),K.state(c,l)) : S.Value}
      K.when(c,z,D.marked_both(t,x),l,cell_src(S.Exact{},K.state(c,t),S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(P.group(x)),S.word(V.mask(x)),S.word(V.mask(P.group(x))),S.bit(D.holder(c,x))),e => both_marked(c,t,x,on,q,inside,e,fit,ok))

def island(+c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +ok: K.Ruled(c,l)) ->
  {S.bind(K.state(c,D.with_frames(l,D.stored(K.ruled(c),K.ruled_frames(c,l),D.frames(l)))),+v => publish_src(S.Exact{},v,S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(P.group(x)),S.word(V.mask(x)),S.word(V.mask(P.group(x))),S.bit(D.holder(c,x)))) == island_src(S.Exact{},K.state(c,l),S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(P.group(x)),S.word(V.mask(x)),S.word(V.mask(P.group(x))),S.bit(D.holder(c,x))) : S.Value}:
  +i = D.island(c)
  +new = D.with_frames(l,D.stored(K.ruled(c),K.ruled_frames(c,l),D.frames(l)))
  +left = S.bind(K.state(c,new),+v => publish_src(S.Exact{},v,S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(P.group(x)),S.word(V.mask(x)),S.word(V.mask(P.group(x))),S.bit(D.holder(c,x))))
  +in = Nat.is_lt(i,S.rows(D.frames(l)))
  +up = S.safe(S.Plus{},63n,D.at(D.frames(l),i,95n),1n)
  %A.get_island(c,l) : {left == S.bind(S.choose(S.binary(S.SignedGt{},S.Exact{},_,S.word(0n)),K.ruling(c,l,_),K.state(c,l)),+v => publish_src(S.Exact{},v,S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(P.group(x)),S.word(V.mask(x)),S.word(V.mask(P.group(x))),S.bit(D.holder(c,x)))) : S.Value}
  %K.ruled_when(c,l,K.ruled(c),K.ruling(c,l,S.word(i)),e => K.ruled_by(c,l,K.meant(K.ruled(c),Bool.and(in,up),e,ok))) :
    {left == S.bind(_,+v => publish_src(S.Exact{},v,S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(P.group(x)),S.word(V.mask(x)),S.word(V.mask(P.group(x))),S.bit(D.holder(c,x)))) : S.Value}
  {==}

def grown(+c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +q: K.Quiet(c), +ok: K.Growing(c,l,x)) ->
  {K.state(c,D.published(c,l,x)) == island_src(S.Exact{},K.state(c,D.with_grown(l,D.more(D.grown(l)))),S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(P.group(x)),S.word(V.mask(x)),S.word(V.mask(P.group(x))),S.bit(D.holder(c,x))) : S.Value}:
  match l:
    case D.Life{+roots,+cells,+frames,+clock,+globals,+bits,+words,+holding,+groups,+live,+grown,+epoch,+local,+nearby,+dirty,+marked,+slots,+mutated}:
      (inside,rest) = ok
      (fit,rest) = rest
      (rooted,rest) = rest
      (seen,rest) = rest
      (more,near) = rest
      +l : D.Life = D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}
      +t : D.Life = D.with_grown(l,D.more(grown))
      +u : D.Life = D.with_frames(t,D.stored(K.ruled(c),K.ruled_frames(c,t),D.frames(t)))
      %island(c,t,x,on,near) : {K.state(c,D.published(c,l,x)) == _ : S.Value}
      publish(c,u,x,on,q,inside,fit,rooted,seen)

def grow(+c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +ok: K.Growing(c,l,x)) ->
  {K.state(c,D.pick(Bool.not(D.discovery(c)),D.published(c,l,x),l)) == grow_src(S.Exact{},K.state(c,l),S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(P.group(x)),S.word(V.mask(x)),S.word(V.mask(P.group(x))),S.bit(D.holder(c,x))) : S.Value}:
  (inside,rest) = ok
  (fit,rest) = rest
  (rooted,rest) = rest
  (seen,rest) = rest
  (more,near) = rest
  +left = K.state(c,D.pick(Bool.not(D.discovery(c)),D.published(c,l,x),l))
  %A.get_discovery(c,l) : {left == S.choose(S.invert(_),S.bind(L.more(S.Exact{},K.state(c,l),129n),+v => island_src(S.Exact{},v,S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(P.group(x)),S.word(V.mask(x)),S.word(V.mask(P.group(x))),S.bit(D.holder(c,x)))),K.state(c,l)) : S.Value}
  %A.more_grown(c,l,more) : {left == S.choose(S.bit(Bool.not(D.discovery(c))),S.bind(_,+v => island_src(S.Exact{},v,S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(P.group(x)),S.word(V.mask(x)),S.word(V.mask(P.group(x))),S.bit(D.holder(c,x)))),K.state(c,l)) : S.Value}
  K.when(c,Bool.not(D.discovery(c)),D.published(c,l,x),l,island_src(S.Exact{},K.state(c,D.with_grown(l,D.more(D.grown(l)))),S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(P.group(x)),S.word(V.mask(x)),S.word(V.mask(P.group(x))),S.bit(D.holder(c,x))),
    e => grown(c,l,x,on,K.quiet_of(D.discovery(c),e),ok))

def either_grown(+c: D.Fixed, +b: Bool, +p: D.Life, +q: D.Life, +x: Nat,
                 yes: {K.state(c,K.after_up(c,p,x)) == grow_src(S.Exact{},K.state(c,p),S.word(x),S.bit(True{}),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(P.group(x)),S.word(V.mask(x)),S.word(V.mask(P.group(x))),S.bit(D.holder(c,x))) : S.Value},
                 no: {K.state(c,K.after_up(c,q,x)) == grow_src(S.Exact{},K.state(c,q),S.word(x),S.bit(True{}),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(P.group(x)),S.word(V.mask(x)),S.word(V.mask(P.group(x))),S.bit(D.holder(c,x))) : S.Value}) ->
  {K.state(c,K.after_up(c,D.pick(b,p,q),x)) == S.bind(K.state(c,D.pick(b,p,q)),+v => grow_src(S.Exact{},v,S.word(x),S.bit(True{}),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(P.group(x)),S.word(V.mask(x)),S.word(V.mask(P.group(x))),S.bit(D.holder(c,x)))) : S.Value}:
  match b:
    case True{}: yes
    case False{}: no

def nearby_up(+c: D.Fixed, +l: D.Life, +x: Nat, +ok: K.Placed(x,D.local(l),D.nearby(l)), +more: K.Growing(c,l,x)) ->
  {K.state(c,K.after_up(c,D.pick(D.shared(c,x),l,D.kept(l,x,True{})),x)) == nearby_src(S.Exact{},K.state(c,l),S.word(x),S.bit(True{}),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(P.group(x)),S.word(V.mask(x)),S.word(V.mask(P.group(x))),S.bit(D.holder(c,x))) : S.Value}:
  +k = D.kept(l,x,True{})
  %K.unless(c,D.shared(c,x),k,l,S.chain(L.edit(S.Exact{},S.BitOr{64n},K.state(c,l),214n,S.word(P.group(x)),S.word(V.mask(x))),+v => L.set215_src(S.Exact{},v,S.word(x),S.bit(True{}),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(P.group(x)),S.word(V.mask(x)),S.word(V.mask(P.group(x))),S.bit(D.holder(c,x)))),K.kept_up(c,l,x,ok)) :
    {K.state(c,K.after_up(c,D.pick(D.shared(c,x),l,k),x)) == S.bind(_,+v => grow_src(S.Exact{},v,S.word(x),S.bit(True{}),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(P.group(x)),S.word(V.mask(x)),S.word(V.mask(P.group(x))),S.bit(D.holder(c,x)))) : S.Value}
  either_grown(c,D.shared(c,x),l,k,x,grow(c,l,x,True{},more),grow(c,k,x,True{},K.kept_grows(c,l,x,more)))

def set89_is(+v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) ->
  {S.chain(L.edit(S.Exact{},S.BitOr{64n},v,89n,L.high(w),q),+v => nearby_src(S.Exact{},v,x,y,r,w,b,q,h)) == set89_src(S.Exact{},v,x,y,r,w,b,q,h) : S.Value}: {==}

def holder_up(+c: D.Fixed, +l: D.Life, +x: Nat, +ok: K.Kept(l,x), +more: K.Growing(c,l,x)) ->
  {K.state(c,K.held_then(c,l,x,True{})) == S.chain(L.edit(S.Exact{},S.BitOr{64n},K.state(c,l),88n,S.word(P.group(x)),S.word(V.mask(x))),+v => set89_src(S.Exact{},v,S.word(x),S.bit(True{}),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(P.group(x)),S.word(V.mask(x)),S.word(V.mask(P.group(x))),S.bit(D.holder(c,x)))) : S.Value}:
  match l:
    case D.Life{+roots,+cells,+frames,+clock,+globals,+bits,+words,+holding,+groups,+live,+grown,+epoch,+local,+nearby,+dirty,+marked,+slots,+mutated}:
      (here,near) = ok
      (first,second) = here
      +l : D.Life = D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}
      +t : D.Life = D.with_holding(l,D.turned(True{},holding,x))
      +new = K.state(c,K.held_then(c,l,x,True{}))
      K.after_edit(set89_src,nearby_src,D.record(c,t),D.record(c,D.held(l,x,True{})),S.word(x),S.bit(True{}),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(P.group(x)),S.word(V.mask(x)),S.word(V.mask(P.group(x))),S.bit(D.holder(c,x)),new,
        L.edit(S.Exact{},S.BitOr{64n},K.state(c,l),88n,S.word(P.group(x)),S.word(V.mask(x))),
        L.edit(S.Exact{},S.BitOr{64n},K.state(c,t),89n,L.high(S.word(P.group(x))),S.word(V.mask(P.group(x)))),
        A.edit_holding(c,l,True{},P.group(x),V.mask(x),first),
        set89_is(K.state(c,t),S.word(x),S.bit(True{}),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(P.group(x)),S.word(V.mask(x)),S.word(V.mask(P.group(x))),S.bit(D.holder(c,x))),
        A.edit_groups(c,t,True{},P.group(P.group(x)),V.mask(P.group(x)),second),
        nearby_up(c,D.held(l,x,True{}),x,near,K.held_grows(c,l,x,more)))

def set86_is(+v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) ->
  {S.chain(L.edit(S.Exact{},S.BitOr{64n},v,86n,L.high(w),q),+v => held_up_src(S.Exact{},v,x,y,r,w,b,q,h)) == set86_src(S.Exact{},v,x,y,r,w,b,q,h) : S.Value}: {==}

def held_up_is(+v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) ->
  {S.choose(h,S.chain(L.edit(S.Exact{},S.BitOr{64n},v,88n,w,b),+v => set89_src(S.Exact{},v,x,y,r,w,b,q,h)),v) == held_up_src(S.Exact{},v,x,y,r,w,b,q,h) : S.Value}: {==}

def sides_on(+v: S.Value, +x: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) ->
  {S.chain(L.edit(S.Exact{},S.BitOr{64n},v,85n,w,b),+v => set86_src(S.Exact{},v,x,S.bit(True{}),r,w,b,q,h)) == sides_src(S.Exact{},v,x,S.bit(True{}),r,w,b,q,h) : S.Value}: {==}

def sides_up(+c: D.Fixed, +l: D.Life, +x: Nat, +ok: K.Listed(l,x), +more: K.Growing(c,l,x)) ->
  {K.state(c,D.written(c,l,x,True{})) == sides_src(S.Exact{},K.state(c,l),S.word(x),S.bit(True{}),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(P.group(x)),S.word(V.mask(x)),S.word(V.mask(P.group(x))),S.bit(D.holder(c,x))) : S.Value}:
  match l:
    case D.Life{+roots,+cells,+frames,+clock,+globals,+bits,+words,+holding,+groups,+live,+grown,+epoch,+local,+nearby,+dirty,+marked,+slots,+mutated}:
      (here,later) = ok
      (first,second) = here
      +l : D.Life = D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}
      +t : D.Life = D.with_bits(l,D.turned(True{},bits,x))
      +u : D.Life = D.listed(l,x,True{})
      +new = K.state(c,D.written(c,l,x,True{}))
      %sides_on(K.state(c,l),S.word(x),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(P.group(x)),S.word(V.mask(x)),S.word(V.mask(P.group(x))),S.bit(D.holder(c,x))) : {new == _ : S.Value}
      K.after_edit(set86_src,held_up_src,D.record(c,t),D.record(c,u),S.word(x),S.bit(True{}),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(P.group(x)),S.word(V.mask(x)),S.word(V.mask(P.group(x))),S.bit(D.holder(c,x)),new,
        L.edit(S.Exact{},S.BitOr{64n},K.state(c,l),85n,S.word(P.group(x)),S.word(V.mask(x))),
        L.edit(S.Exact{},S.BitOr{64n},K.state(c,t),86n,L.high(S.word(P.group(x))),S.word(V.mask(P.group(x)))),
        A.edit_bits(c,l,True{},P.group(x),V.mask(x),first),
        set86_is(K.state(c,t),S.word(x),S.bit(True{}),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(P.group(x)),S.word(V.mask(x)),S.word(V.mask(P.group(x))),S.bit(D.holder(c,x))),
        A.edit_words(c,t,True{},P.group(P.group(x)),V.mask(P.group(x)),second),
        (%held_up_is(K.state(c,u),S.word(x),S.bit(True{}),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(P.group(x)),S.word(V.mask(x)),S.word(V.mask(P.group(x))),S.bit(D.holder(c,x))) : {new == _ : S.Value}
        K.when(c,D.holder(c,x),K.held_then(c,u,x,True{}),u,S.chain(L.edit(S.Exact{},S.BitOr{64n},K.state(c,u),88n,S.word(P.group(x)),S.word(V.mask(x))),+v => set89_src(S.Exact{},v,S.word(x),S.bit(True{}),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(P.group(x)),S.word(V.mask(x)),S.word(V.mask(P.group(x))),S.bit(D.holder(c,x)))),
          e => holder_up(c,u,x,later,K.listed_grows(c,l,x,more)))))

# Clearing a bit calls neither function.
def sides_off(+v: S.Value, +x: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) ->
  {L.sides_src(S.Exact{},v,x,S.bit(False{}),r,w,b,q,h) == sides_src(S.Exact{},v,x,S.bit(False{}),r,w,b,q,h) : S.Value}: {==}

def sides(+c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +ok: K.Listed(l,x), +more: K.Growing(c,l,x)) ->
  {K.state(c,D.written(c,l,x,on)) == sides_src(S.Exact{},K.state(c,l),S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(P.group(x)),S.word(V.mask(x)),S.word(V.mask(P.group(x))),S.bit(D.holder(c,x))) : S.Value}:
  match on:
    case True{}: sides_up(c,l,x,ok,more)
    case False{}:
      %sides_off(K.state(c,l),S.word(x),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(P.group(x)),S.word(V.mask(x)),S.word(V.mask(P.group(x))),S.bit(D.holder(c,x))) : {K.state(c,D.written(c,l,x,False{})) == _ : S.Value}
      K.sides_down(c,l,x,ok)

def fitted(+c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +ok: K.Listed(l,x), +more: K.Growing(c,l,x), +has: K.Held(c,x)) ->
  {K.state(c,D.written(c,l,x,on)) == fit_src(S.Exact{},K.state(c,l),S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(P.group(x)),S.blank(),S.blank(),S.blank()) : S.Value}:
  +new = K.state(c,D.written(c,l,x,on))
  %A.one_bit(x) : {new == S.bind(_,+b => S.bind(L.bit_of(S.Exact{},S.word(1n),S.word(P.group(x))),+q => S.bind(L.holder(S.Exact{},K.state(c,l),S.word(P.group(x)),b),+h => sides_src(S.Exact{},K.state(c,l),S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(P.group(x)),b,q,h)))) : S.Value}
  %A.one_bit(P.group(x)) : {new == S.bind(_,+q => S.bind(L.holder(S.Exact{},K.state(c,l),S.word(P.group(x)),S.word(V.mask(x))),+h => sides_src(S.Exact{},K.state(c,l),S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(P.group(x)),S.word(V.mask(x)),q,h))) : S.Value}
  %K.holder_asked(c,l,x,has) : {new == S.bind(_,+h => sides_src(S.Exact{},K.state(c,l),S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.word(P.group(x)),S.word(V.mask(x)),S.word(V.mask(P.group(x))),h)) : S.Value}
  sides(c,l,x,on,ok,more)

def assigned(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +ok: K.Listed(l,x), +more: K.Growing(c,l,x), +has: K.Held(c,x), +long: K.Long(l,x), +wide: K.Wide(u,l)) ->
  {K.state(c,D.written(c,D.with_cells(l,S.replaced(D.cells(l),x,13n,V.byte(on))),x,on)) == L.assign_by(fit_src,u,S.Exact{},K.state(c,l),S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.blank(),S.blank(),S.blank(),S.blank()) : S.Value}:
  match l:
    case D.Life{+roots,+cells,+frames,+clock,+globals,+bits,+words,+holding,+groups,+live,+grown,+epoch,+local,+nearby,+dirty,+marked,+slots,+mutated}:
      (inside,rest) = more
      +l : D.Life = D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}
      +t : D.Life = D.with_cells(l,S.replaced(D.cells(l),x,13n,V.byte(on)))
      +new = K.state(c,D.written(c,t,x,on))
      K.assign_on(fit_src,u,K.state(c,t),S.word(x),S.word(P.group(x)),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},K.state(c,l),new,
        D.record(c,t),S.Word{x},S.Word{P.group(x)},{==},{==},{==})(
        K.flag_set(c,l,x,on,inside),{==},K.longer(c,t,x,on,long),K.wider(c,t,u,wide),
        fitted(c,t,x,on,ok,K.flag_grows(c,l,x,on,more),has))

# The first statements with any number of bits in a word. Written out, the
# product of 64 and a length of a table is too large to check.
def tick_by(+u: Nat, +p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  S.bind(L.more(p,v,72n),+v => L.assign_by(fit_src,u,p,v,x,y,r,w,b,q,h))

def visible_by(+u: Nat, +p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  S.bind(S.choose(S.binary(S.And{},p,S.invert(S.member(v,143n)),L.at_root(p,v,x)),L.more(p,v,130n),v),+v => tick_by(u,p,v,x,y,r,w,b,q,h))

def shared_by(+u: Nat, +p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  S.bind(S.choose(L.global(p,r),L.globals_src(p,v,x,y,r,w,b,q,h),v),+v => visible_by(u,p,v,x,y,r,w,b,q,h))

def keyed_by(+u: Nat, +p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  S.bind(S.apply(~S.index,S.member(v,60n),x),+r => shared_by(u,p,v,x,y,r,w,b,q,h))

def worked_by(+u: Nat, +p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  S.bind(S.choose(S.binary(S.And{},p,S.member(v,287n),L.at_root(p,v,x)),L.more(p,v,290n),v),+v => keyed_by(u,p,v,x,y,r,w,b,q,h))

def guard_by(+u: Nat, +p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) -> S.Value:
  S.seq(v,S.seq(x,S.seq(y,S.choose(S.binary(S.Eq{},p,S.binary(S.Ne{},p,L.read(v,7n,x,13n),S.word(0n)),y),v,worked_by(u,p,v,x,y,r,w,b,q,h)))))

def tick_is(+u: Nat, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) ->
  {S.bind(L.more(S.Exact{},v,72n),+v => L.assign_by(fit_src,u,S.Exact{},v,x,y,r,w,b,q,h)) == tick_by(u,S.Exact{},v,x,y,r,w,b,q,h) : S.Value}: {==}

def ticked(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +next: U.Next(D.clock(l)), +ready: U.Ready(u,c,l,x)) ->
  {U.state(c,D.written(c,D.with_cells(D.with_clock(l,D.more(D.clock(l))),S.replaced(D.cells(l),x,13n,V.byte(on))),x,on)) == tick_by(u,S.Exact{},U.state(c,l),S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.blank(),S.blank(),S.blank(),S.blank()) : S.Value}:
  match l:
    case D.Life{+roots,+cells,+frames,+clock,+globals,+bits,+words,+holding,+groups,+live,+grown,+epoch,+local,+nearby,+dirty,+marked,+slots,+mutated}:
      (listed,rest) = ready
      (more,rest) = rest
      (has,rest) = rest
      (long,wide) = rest
      +l : D.Life = D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}
      +t : D.Life = D.with_clock(l,D.more(D.clock(l)))
      +new = U.state(c,D.written(c,D.with_cells(t,S.replaced(D.cells(l),x,13n,V.byte(on))),x,on))
      %tick_is(u,U.state(c,l),S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.blank(),S.blank(),S.blank(),S.blank()) : {new == _ : S.Value}
      K.then_by(+v => L.assign_by(fit_src,u,S.Exact{},v,S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.blank(),S.blank(),S.blank(),S.blank()),U.state(c,t),D.record(c,t),new,L.more(S.Exact{},U.state(c,l),72n),{==},A.more_clock(c,l,next),
        (%U.clock_apart(l,D.more(D.clock(l))) : {U.state(c,D.written(c,D.with_cells(t,S.replaced(_,x,13n,V.byte(on))),x,on)) == L.assign_by(fit_src,u,S.Exact{},U.state(c,t),S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.blank(),S.blank(),S.blank(),S.blank()) : S.Value}
          assigned(u,c,t,x,on,listed,more,has,long,wide)))

def visible_is(+u: Nat, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) ->
  {S.bind(S.choose(S.binary(S.And{},S.Exact{},S.invert(S.member(v,143n)),L.at_root(S.Exact{},v,x)),L.more(S.Exact{},v,130n),v),+v => tick_by(u,S.Exact{},v,x,y,r,w,b,q,h)) == visible_by(u,S.Exact{},v,x,y,r,w,b,q,h) : S.Value}: {==}

def seen(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +inside: U.In(x,D.cells(l)), +up: U.Next(D.epoch(l)), +next: U.Next(D.clock(l)),
         +ready: U.Ready(u,c,D.with_epoch(l,D.raised(D.visible(c,l,x),D.epoch(l))),x)) ->
  {U.state(c,D.written(c,D.entered(c,l,x,on),x,on)) == visible_by(u,S.Exact{},U.state(c,l),S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.blank(),S.blank(),S.blank(),S.blank()) : S.Value}:
  match l:
    case D.Life{+roots,+cells,+frames,+clock,+globals,+bits,+words,+holding,+groups,+live,+grown,+epoch,+local,+nearby,+dirty,+marked,+slots,+mutated}:
      +l : D.Life = D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}
      +n = D.raised(D.visible(c,l,x),D.epoch(l))
      +t : D.Life = D.with_epoch(l,n)
      +new = U.state(c,D.written(c,D.entered(c,l,x,on),x,on))
      %visible_is(u,U.state(c,l),S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.blank(),S.blank(),S.blank(),S.blank()) : {new == _ : S.Value}
      K.then_by(+v => tick_by(u,S.Exact{},v,S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.blank(),S.blank(),S.blank(),S.blank()),U.state(c,t),D.record(c,t),new,
        S.choose(S.binary(S.And{},S.Exact{},S.invert(S.member(U.state(c,l),143n)),L.at_root(S.Exact{},U.state(c,l),S.word(x))),L.more(S.Exact{},U.state(c,l),130n),U.state(c,l)),
        {==},U.risen(c,l,x,inside,up),
        (%U.entered_is(c,l,x,on) : {U.state(c,D.written(c,_,x,on)) == tick_by(u,S.Exact{},U.state(c,t),S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.blank(),S.blank(),S.blank(),S.blank()) : S.Value}
          ticked(u,c,t,x,on,next,ready)))

def shared_is(+u: Nat, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) ->
  {S.bind(S.choose(L.global(S.Exact{},r),L.globals_src(S.Exact{},v,x,y,r,w,b,q,h),v),+v => visible_by(u,S.Exact{},v,x,y,r,w,b,q,h)) == shared_by(u,S.Exact{},v,x,y,r,w,b,q,h) : S.Value}: {==}

def shared(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +fits: U.Fits(u,c,l,x,on), ok: U.Symbol(c,l,x)) ->
  {U.state(c,U.after_count(c,l,x,on)) == shared_by(u,S.Exact{},U.state(c,l),S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.blank(),S.blank(),S.blank(),S.blank()) : S.Value}:
  match l:
    case D.Life{+roots,+cells,+frames,+clock,+globals,+bits,+words,+holding,+groups,+live,+grown,+epoch,+local,+nearby,+dirty,+marked,+slots,+mutated}:
      (inside,rest) = fits
      (keyed,rest) = rest
      (next,rest) = rest
      (count,rest) = rest
      (up,rest) = rest
      (tick,ready) = rest
      +l : D.Life = D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}
      +new = U.state(c,U.after_count(c,l,x,on))
      +t : D.Life = D.counted(c,l,x,on)
      %shared_is(u,U.state(c,l),S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.blank(),S.blank(),S.blank(),S.blank()) : {new == _ : S.Value}
      K.then_by(+v => visible_by(u,S.Exact{},v,S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.blank(),S.blank(),S.blank(),S.blank()),U.state(c,t),D.record(c,t),new,
        S.choose(L.global(S.Exact{},S.Good{S.Row{S.row_at(D.keys(c),x)}}),L.globals_src(S.Exact{},U.state(c,l),S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.blank(),S.blank(),S.blank(),S.blank()),U.state(c,l)),
        {==},(%U.counted_is(c,l,x,on) : {U.state(c,_) == S.choose(L.global(S.Exact{},S.Good{S.Row{S.row_at(D.keys(c),x)}}),L.globals_src(S.Exact{},U.state(c,l),S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.blank(),S.blank(),S.blank(),S.blank()),U.state(c,l)) : S.Value}
          (%U.global_is(c,x) : {U.state(c,U.counted_if(D.shared(c,x),c,l,x,on)) == S.choose(_,L.globals_src(S.Exact{},U.state(c,l),S.word(x),S.bit(on),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.blank(),S.blank(),S.blank(),S.blank()),U.state(c,l)) : S.Value}
            U.counted(c,l,x,on,D.shared(c,x),inside,next,count,ok))),
        seen(u,c,t,x,on,inside,up,tick,ready))

def keyed_is(+u: Nat, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) ->
  {S.bind(S.apply(~S.index,S.member(v,60n),x),+r => shared_by(u,S.Exact{},v,x,y,r,w,b,q,h)) == keyed_by(u,S.Exact{},v,x,y,r,w,b,q,h) : S.Value}: {==}

def keyed(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +fits: U.Fits(u,c,l,x,on), ok: U.Symbol(c,l,x)) ->
  {U.state(c,U.after_count(c,l,x,on)) == keyed_by(u,S.Exact{},U.state(c,l),S.word(x),S.bit(on),S.blank(),S.blank(),S.blank(),S.blank(),S.blank()) : S.Value}:
  (inside,rest) = fits
  (here,rest) = rest
  %keyed_is(u,U.state(c,l),S.word(x),S.bit(on),S.blank(),S.blank(),S.blank(),S.blank(),S.blank()) : {U.state(c,U.after_count(c,l,x,on)) == _ : S.Value}
  K.then_by(+r => shared_by(u,S.Exact{},U.state(c,l),S.word(x),S.bit(on),r,S.blank(),S.blank(),S.blank(),S.blank()),S.Good{S.Row{S.row_at(D.keys(c),x)}},S.Row{S.row_at(D.keys(c),x)},U.state(c,U.after_count(c,l,x,on)),
    S.apply(~S.index,S.member(U.state(c,l),60n),S.word(x)),{==},U.key_row(c,l,x,here),shared(u,c,l,x,on,fits,ok))

def worked_is(+u: Nat, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) ->
  {S.bind(S.choose(S.binary(S.And{},S.Exact{},S.member(v,287n),L.at_root(S.Exact{},v,x)),L.more(S.Exact{},v,290n),v),+v => keyed_by(u,S.Exact{},v,x,y,r,w,b,q,h)) == worked_by(u,S.Exact{},v,x,y,r,w,b,q,h) : S.Value}: {==}

def worked(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +work: U.Next(D.mutated(l)), +fits: U.Fits(u,c,l,x,on), ok: U.Symbol(c,l,x)) ->
  {U.state(c,D.changed(c,l,x,on)) == worked_by(u,S.Exact{},U.state(c,l),S.word(x),S.bit(on),S.blank(),S.blank(),S.blank(),S.blank(),S.blank()) : S.Value}:
  match l:
    case D.Life{+roots,+cells,+frames,+clock,+globals,+bits,+words,+holding,+groups,+live,+grown,+epoch,+local,+nearby,+dirty,+marked,+slots,+mutated}:
      (inside,rest) = fits
      +l : D.Life = D.Life{roots,cells,frames,clock,globals,bits,words,holding,groups,live,grown,epoch,local,nearby,dirty,marked,slots,mutated}
      +t : D.Life = D.worked(c,l,x)
      %worked_is(u,U.state(c,l),S.word(x),S.bit(on),S.blank(),S.blank(),S.blank(),S.blank(),S.blank()) : {U.state(c,D.changed(c,l,x,on)) == _ : S.Value}
      K.then_by(+v => keyed_by(u,S.Exact{},v,S.word(x),S.bit(on),S.blank(),S.blank(),S.blank(),S.blank(),S.blank()),U.state(c,t),D.record(c,t),U.state(c,D.changed(c,l,x,on)),S.choose(S.binary(S.And{},S.Exact{},S.member(U.state(c,l),287n),L.at_root(S.Exact{},U.state(c,l),S.word(x))),L.more(S.Exact{},U.state(c,l),290n),U.state(c,l)),{==},U.moved(c,l,x,inside,work),
        keyed(u,c,t,x,on,fits,ok))

# The whole source reaches the final state.
def reached(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +inside: U.In(x,D.cells(l)), +work: U.Next(D.mutated(l)),
            fits: @yes:U.On(D.changes(l,x,on)) -> U.Fits(u,c,l,x,on), ok: U.Symbol(c,l,x)) ->
  {U.state(c,D.final(c,l,x,on)) == guard_by(u,S.Exact{},U.state(c,l),S.word(x),S.bit(on),S.blank(),S.blank(),S.blank(),S.blank(),S.blank()) : S.Value}:
  +a = Bool.not(Nat.is_eq(D.at(D.cells(l),x,13n),0n))
  +src = worked_by(u,S.Exact{},U.state(c,l),S.word(x),S.bit(on),S.blank(),S.blank(),S.blank(),S.blank(),S.blank())
  %A.read_cells(c,l,x,13n,inside) : {U.state(c,D.final(c,l,x,on)) ==
    S.choose(S.binary(S.Eq{},S.Exact{},S.binary(S.Ne{},S.Exact{},_,S.word(0n)),S.bit(on)),U.state(c,l),src) : S.Value}
  %U.turned_to(a,on,U.state(c,D.changed(c,l,x,on)),src,U.state(c,l),yes => worked(u,c,l,x,on,work,fits(yes),ok)) : {U.state(c,D.final(c,l,x,on)) == _ : S.Value}
  A.settle(c,D.changes(l,x,on),D.changed(c,l,x,on),l)

def words_of_64(+p: S.Policy, +v: S.Value, +x: S.Value, +y: S.Value, +r: S.Value, +w: S.Value, +b: S.Value, +q: S.Value, +h: S.Value) ->
  {guard_by(64n,p,v,x,y,r,w,b,q,h) == guard_src(p,v,x,y,r,w,b,q,h) : S.Value}: {==}
