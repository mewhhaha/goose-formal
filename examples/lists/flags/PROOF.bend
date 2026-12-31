import Base
import ./LAWS.bend as Laws
import ./Safety.bend as Safety
import ./Capture.bend as C
import ./Model.bend as M
import ./Bits.bend as B
import ./Contracts.bend as Checks
import ./Countdown.bend as Count
import ./Goose.bend as G
import ./Requires.bend as Requires
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Token.bend as Tk
import ./Visits.bend as V

def scan_entry(rules: Checks.Rules) -> G.Expr:
  match rules:
    case Checks.CheckCall{_,x,_}: x
    case _: G.Abort{}

def held_entry() -> G.Expr:
  scan_entry(Requires.rules())

def record(+ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>) -> S.Value:
  S.put(4n,S.table(ps),S.put(5n,S.table(ts),S.put(21n,S.table(hs),S.blank())))

def col(+xs: List<&2,List<&2,Nat>>, i: S.Value, c: Nat) -> S.Value:
  S.apply(~S.column,S.table(xs),S.apply(~S.pair,i,S.word(c)))

def allowed_kind(+xs: List<&2,List<&2,Nat>>, +i: S.Value, n: Nat) -> S.Value:
  S.binary(S.Eq{},S.Exact{},col(xs,i,0n),S.word(n))

# The condition on the fields of one type, from one node on.
def follow(k: Nat, +ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>, +j: S.Value) -> S.Value:
  match k:
    case 0n: S.Fault{}
    case 1n+n:
      S.choose(S.binary(S.SignedGe{},S.Exact{},j,S.word(0n)),
        S.choose(S.invert(S.binary(S.SignedLt{},S.Exact{},S.widen32(col(ps,j,10n)),S.length(S.table(ts)))),S.bit(False{}),
          S.bind(S.widen32(col(ps,j,6n)),+j => follow(n,ps,ts,hs,j))),
        S.bit(True{}))

# The condition on one type.
def type_fits(+ts: List<&2,List<&2,Nat>>, +i: S.Value, fields: S.Value) -> S.Value:
  S.binary(S.And{},S.Exact{},
    S.binary(S.Or{},S.Exact{},S.binary(S.Ne{},S.Exact{},col(ts,i,0n),S.word(5n)),
      S.binary(S.SignedLt{},S.Exact{},col(ts,i,1n),S.length(S.table(ts)))),
    S.choose(S.binary(S.Or{},S.Exact{},S.binary(S.Or{},S.Exact{},allowed_kind(ts,i,8n),allowed_kind(ts,i,9n)),allowed_kind(ts,i,13n)),
      S.seq(col(ts,i,4n),fields),S.bit(True{})))

def fit(+ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>, +i: S.Value) -> S.Value:
  type_fits(ts,i,follow(1n+S.rows(ps),ps,ts,hs,col(ts,i,4n)))

def rounds(k: Nat, +ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>, +i: S.Value) -> S.Value:
  match k:
    case 0n: S.Fault{}
    case 1n+n:
      S.choose(S.binary(S.SignedLt{},S.Exact{},i,S.length(S.table(ts))),
        S.choose(fit(ps,ts,hs,i),S.bind(S.calculate(S.Plus{},False{},S.Exact{},i,S.word(1n)),+i => rounds(n,ps,ts,hs,i)),S.bit(False{})),
        S.bit(True{}))

def Answer(+v: S.Value) -> Type:
  &b: Bool -> {v == S.bit(b) : S.Value}

def caller_env(+answers: S.Atom, +r: S.Value, +ty: S.Value, +i: S.Value, e: G.Env) -> G.Env:
  G.Bind{5n,i,G.Bind{512n,S.Good{answers},G.Bind{4n,ty,G.Bind{3n,r,e}}}}

def caller_allowed_test() -> G.Expr:
  G.Binary{S.SignedGe{}, G.Name{6n}, G.Integer{0n}}

def caller_stop() -> G.Expr:
  G.Not{G.Binary{S.SignedLt{}, G.Widen32{G.Column{G.Member{3n, 4n}, G.Pair{G.Name{6n}, G.Integer{10n}}}}, G.Length{G.Member{3n, 5n}}}}

def caller_step() -> G.Expr:
  G.Widen32{G.Column{G.Member{3n, 4n}, G.Pair{G.Name{6n}, G.Integer{6n}}}}

def caller_nodes(k: Nat) -> G.Expr:
  G.walk(k,6n,caller_allowed_test(),caller_stop(),G.Boolean{False{}},caller_step(),G.Boolean{True{}})

def caller_table_test(e: G.Expr) -> G.Expr:
  match e:
    case G.If{_,_,G.Binary{_,_,G.If{_,G.Let{_,_,G.Let{_,_,G.Let{_,_,G.Let{_,_,G.LimitedRows{_,_,x}}}}},_}}}: x
    case _: G.Abort{}

def caller_body(+answers: S.Atom, +ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>) -> G.Expr:
  G.unfold(12n,False{},caller_table_test(held_entry()),caller_env(answers,record(ps,ts,hs),S.word(0n),S.word(0n),G.EmptyEnv{}))

def caller_raw_nodes(k: Nat, +ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>, +j: S.Value, +m: G.Env, +child: G.Expr,
              +same: {G.lookup(m,3n) == record(ps,ts,hs) : S.Value}) ->
  {G.execute(G.plug(caller_nodes(k),0n,child),G.Bind{6n,j,m},S.Exact{}) == follow(k,ps,ts,hs,j) : S.Value}:
  match k:
    case 0n: {==}
    case 1n+ +n:
      +x = S.widen32(col(ps,j,6n))
      %caller_raw_nodes(n,ps,ts,hs,x,G.Bind{6n,j,m},child,same) :
        {G.execute(G.plug(caller_nodes(1n+n),0n,child),G.Bind{6n,j,m},S.Exact{}) ==
         S.choose(S.binary(S.SignedGe{},S.Exact{},j,S.word(0n)),
           S.choose(S.invert(S.binary(S.SignedLt{},S.Exact{},S.widen32(col(ps,j,10n)),S.length(S.table(ts)))),S.bit(False{}),S.seq(x,_)),
           S.bit(True{})) : S.Value}
      %Equal.sym(S.Value,G.lookup(m,3n),record(ps,ts,hs),same) :
        {S.choose(S.binary(S.SignedGe{},S.Exact{},j,S.word(0n)),
           S.choose(S.invert(S.binary(S.SignedLt{},S.Exact{},S.widen32(S.apply(~S.column,S.member(_,4n),S.apply(~S.pair,j,S.word(10n)))),S.length(S.member(_,5n)))),S.bit(False{}),
             S.seq(S.widen32(S.apply(~S.column,S.member(_,4n),S.apply(~S.pair,j,S.word(6n)))),
               G.execute(G.plug(caller_nodes(n),0n,child),G.Bind{6n,S.widen32(S.apply(~S.column,S.member(_,4n),S.apply(~S.pair,j,S.word(6n)))),G.Bind{6n,j,m}},S.Exact{}))),
           S.bit(True{})) ==
         S.choose(S.binary(S.SignedGe{},S.Exact{},j,S.word(0n)),
           S.choose(S.invert(S.binary(S.SignedLt{},S.Exact{},S.widen32(col(ps,j,10n)),S.length(S.table(ts)))),S.bit(False{}),
             S.seq(x,G.execute(G.plug(caller_nodes(n),0n,child),G.Bind{6n,x,G.Bind{6n,j,m}},S.Exact{}))),
           S.bit(True{})) : S.Value}
      {==}

def caller_raw_rounds(+answers: S.Atom, k: Nat, +ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>, +ty: S.Atom, +i: S.Value, +e: G.Env) ->
  {G.execute(G.descend(k,0n,caller_body(answers,ps,ts,hs)),caller_env(answers,record(ps,ts,hs),S.Good{ty},i,e),S.Exact{}) == rounds(k,ps,ts,hs,i) : S.Value}:
  match k:
    case 0n: {==}
    case 1n+ +n:
      +m = caller_env(answers,record(ps,ts,hs),S.Good{ty},i,e)
      +next = S.calculate(S.Plus{},False{},S.Exact{},i,S.word(1n))
      %caller_raw_rounds(answers,n,ps,ts,hs,ty,next,m) :
        {G.execute(G.descend(1n+n,0n,caller_body(answers,ps,ts,hs)),m,S.Exact{}) ==
          S.choose(S.binary(S.SignedLt{},S.Exact{},i,S.length(S.table(ts))),S.choose(fit(ps,ts,hs,i),S.seq(next,_),S.bit(False{})),S.bit(True{})) : S.Value}
      %caller_raw_nodes(1n+S.rows(ps),ps,ts,hs,col(ts,i,4n),m,G.descend(n,0n,caller_body(answers,ps,ts,hs)),{==}) :
        {G.execute(G.descend(1n+n,0n,caller_body(answers,ps,ts,hs)),m,S.Exact{}) ==
          S.choose(S.binary(S.SignedLt{},S.Exact{},i,S.length(S.table(ts))),S.choose(type_fits(ts,i,_),
            S.seq(next,G.execute(G.descend(n,0n,caller_body(answers,ps,ts,hs)),caller_env(answers,record(ps,ts,hs),S.Good{ty},next,m),S.Exact{})),S.bit(False{})),S.bit(True{})) : S.Value}
      {==}

def aggregate_type(+kind: S.Value) -> S.Value:
  S.binary(S.Or{},S.Exact{},S.binary(S.Or{},S.Exact{},S.binary(S.Or{},S.Exact{},
    S.binary(S.Eq{},S.Exact{},kind,S.word(5n)),S.binary(S.Eq{},S.Exact{},kind,S.word(8n))),
    S.binary(S.Eq{},S.Exact{},kind,S.word(9n))),S.binary(S.Eq{},S.Exact{},kind,S.word(13n)))

def willing(+neg: Bool, +less: Bool, +inside: Bool, +kind: Nat, +scan: S.Value) -> S.Value:
  S.choose(S.bit(neg),S.bit(True{}),S.choose(S.bit(less),
    S.choose(aggregate_type(S.within(inside,S.word(kind))),scan,S.bit(True{})),S.bit(False{})))

def request(+answers: S.Atom, +saved: G.Env,+ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>, +w: Nat) ->
  {G.eval(held_entry(),G.Bind{4n,S.word(w),G.Bind{3n,record(ps,ts,hs),G.Bind{512n,S.Good{answers},saved}}},S.Exact{}) ==
    willing(Cmp.is_lt(Z.compare(w,0n)),Cmp.is_lt(Z.compare(w,S.rows(ts))),Nat.is_lt(w,S.rows(ts)),
      S.cell(S.row_at(ts,w),0n),rounds(1n+S.rows(ts),ps,ts,hs,S.word(0n))) : S.Value}:
  %caller_raw_rounds(answers,1n+S.rows(ts),ps,ts,hs,S.Word{w},S.word(0n),G.Bind{4n,S.word(w),G.Bind{3n,record(ps,ts,hs),G.Bind{512n,S.Good{answers},saved}}}) :
    {G.eval(held_entry(),G.Bind{4n,S.word(w),G.Bind{3n,record(ps,ts,hs),G.Bind{512n,S.Good{answers},saved}}},S.Exact{}) ==
      willing(Cmp.is_lt(Z.compare(w,0n)),Cmp.is_lt(Z.compare(w,S.rows(ts))),Nat.is_lt(w,S.rows(ts)),S.cell(S.row_at(ts,w),0n),_) : S.Value}
  {==}

def Agrees(+a: S.Value, +b: S.Value) -> Type:
  Answer(a) & {b == a : S.Value}

def fixed_bit(+a: Bool) -> Agrees(S.bit(a),S.bit(a)):
  ((a,{==}),{==})

def probe_env(+r: S.Value, +b: Bool, +flags: List<&2,Nat>, +w: S.Value) -> G.Env:
  G.Bind{2n,w,G.Bind{1n,S.put(134n,S.bit(b),S.put(307n,S.view(flags),S.blank())),G.Bind{0n,r,G.EmptyEnv{}}}}



def probe_flag(+v: S.Value) -> S.Value:
  S.binary(S.Ne{},S.Exact{},S.binary(S.BitAnd{8n},S.Exact{},v,S.word(2n)),S.word(0n))

def probe_fetch(+flags: List<&2,Nat>, +w: Nat) -> S.Value:
  probe_flag(S.apply(~S.index,S.view(flags),S.word(w)))

def twice_within(+u: Bool, +v: Nat) -> S.Value:
  S.within(u,S.within(u,S.word(v)))

def probe_inside(+u: Bool, +v: Nat, yes: V.Yes(u)) ->
  Answer(probe_flag(twice_within(u,v))):
  %Equal.sym(Bool,u,True{},yes) : Answer(probe_flag(twice_within(_,v)))
  (Nat.is_ne(B.masked(8n,v,2n),0n),{==})

def probe_byte(+flags: List<&2,Nat>, +w: Nat, yes: V.Yes(Nat.is_lt(w,S.count(flags)))) ->
  Answer(probe_fetch(flags,w)):
  %Count.fetched(flags,w) :
    Answer(probe_flag(S.within(Nat.is_lt(w,S.count(flags)),_)))
  probe_inside(Nat.is_lt(w,S.count(flags)),Count.element(flags,w),yes)

def probe_branch(+neg: Bool, +eager: Bool, +below: Bool, +at: S.Value, +tail: S.Value) -> S.Value:
  S.choose(S.bit(neg),S.bit(False{}),S.choose(S.choose(S.bit(eager),S.bit(below),S.bit(False{})),at,tail))

def probe_wants(+neg: Bool, +eager: Bool, +below: Bool, +inside: Bool, +tail: S.Value) -> S.Value:
  S.choose(S.bit(neg),S.bit(True{}),S.choose(S.choose(S.bit(eager),S.bit(below),S.bit(False{})),S.bit(inside),tail))

def probe_true(b: Bool, ok: {S.bit(b) == S.bit(True{}) : S.Value}) -> V.Yes(b):
  match b:
    case True{}: {==}
    case False{}: Empty.absurd(V.Yes(False{}),Tk.yes(S.bit(False{}),ok))

def probe_agreement(neg: Bool, eager: Bool, below: Bool, +inside: Bool, +at: S.Value, +tail: S.Value, +a: S.Value, +b: S.Value,
                    ok: {probe_wants(neg,eager,below,inside,tail) == S.bit(True{}) : S.Value},
                    hit: V.Yes(inside) -> Answer(at),
                    miss: {tail == S.bit(True{}) : S.Value} -> Agrees(a,b)) ->
  Agrees(probe_branch(neg,eager,below,at,a),probe_branch(neg,eager,below,at,b)):
  match neg eager below:
    case True{} _ _: fixed_bit(False{})
    case False{} False{} _: miss(ok)
    case False{} True{} False{}: miss(ok)
    case False{} True{} True{}: (hit(probe_true(inside,ok)),{==})

def root_env(+answers: S.Atom, +l: S.Atom, +r: S.Value, +ty: S.Value, +i: S.Value, e: G.Env) -> G.Env:
  G.Bind{3n,i,G.Bind{512n,S.Good{answers},G.Bind{2n,ty,G.Bind{1n,S.Good{l},G.Bind{0n,r,e}}}}}

def root_allowed_test() -> G.Expr:
  G.Binary{S.SignedGe{}, G.Name{4n}, G.Integer{0n}}

def root_stop() -> G.Expr:
  G.Not{G.Binary{S.SignedLt{}, G.Widen32{G.Column{G.Member{0n, 4n}, G.Pair{G.Name{4n}, G.Integer{10n}}}}, G.Length{G.Member{0n, 5n}}}}

def root_step() -> G.Expr:
  G.Widen32{G.Column{G.Member{0n, 4n}, G.Pair{G.Name{4n}, G.Integer{6n}}}}

def root_nodes(k: Nat) -> G.Expr:
  G.walk(k,4n,root_allowed_test(),root_stop(),G.Boolean{False{}},root_step(),G.Boolean{True{}})

def root_table_test(e: G.Expr) -> G.Expr:
  match e:
    case G.If{_,_,G.If{_,_,G.If{_,_,G.Binary{_,_,G.If{_,G.Let{_,_,G.Let{_,_,G.Let{_,_,G.Let{_,_,G.Let{_,_,G.LimitedRows{_,_,x}}}}}},_}}}}}: x
    case _: G.Abort{}

def root_body(+answers: S.Atom, +ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>) -> G.Expr:
  G.unfold(12n,False{},root_table_test(Requires.entry()),root_env(answers,S.EmptyRecord{},record(ps,ts,hs),S.word(0n),S.word(0n),G.EmptyEnv{}))

def root_raw_nodes(k: Nat, +ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>, +j: S.Value, +m: G.Env, +child: G.Expr,
              +same: {G.lookup(m,0n) == record(ps,ts,hs) : S.Value}) ->
  {G.execute(G.plug(root_nodes(k),0n,child),G.Bind{4n,j,m},S.Exact{}) == follow(k,ps,ts,hs,j) : S.Value}:
  match k:
    case 0n: {==}
    case 1n+ +n:
      +x = S.widen32(col(ps,j,6n))
      %root_raw_nodes(n,ps,ts,hs,x,G.Bind{4n,j,m},child,same) :
        {G.execute(G.plug(root_nodes(1n+n),0n,child),G.Bind{4n,j,m},S.Exact{}) ==
         S.choose(S.binary(S.SignedGe{},S.Exact{},j,S.word(0n)),
           S.choose(S.invert(S.binary(S.SignedLt{},S.Exact{},S.widen32(col(ps,j,10n)),S.length(S.table(ts)))),S.bit(False{}),S.seq(x,_)),
           S.bit(True{})) : S.Value}
      %Equal.sym(S.Value,G.lookup(m,0n),record(ps,ts,hs),same) :
        {S.choose(S.binary(S.SignedGe{},S.Exact{},j,S.word(0n)),
           S.choose(S.invert(S.binary(S.SignedLt{},S.Exact{},S.widen32(S.apply(~S.column,S.member(_,4n),S.apply(~S.pair,j,S.word(10n)))),S.length(S.member(_,5n)))),S.bit(False{}),
             S.seq(S.widen32(S.apply(~S.column,S.member(_,4n),S.apply(~S.pair,j,S.word(6n)))),
               G.execute(G.plug(root_nodes(n),0n,child),G.Bind{4n,S.widen32(S.apply(~S.column,S.member(_,4n),S.apply(~S.pair,j,S.word(6n)))),G.Bind{4n,j,m}},S.Exact{}))),
           S.bit(True{})) ==
         S.choose(S.binary(S.SignedGe{},S.Exact{},j,S.word(0n)),
           S.choose(S.invert(S.binary(S.SignedLt{},S.Exact{},S.widen32(col(ps,j,10n)),S.length(S.table(ts)))),S.bit(False{}),
             S.seq(x,G.execute(G.plug(root_nodes(n),0n,child),G.Bind{4n,x,G.Bind{4n,j,m}},S.Exact{}))),
           S.bit(True{})) : S.Value}
      {==}

def root_raw_rounds(+answers: S.Atom, k: Nat, +l: S.Atom, +ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>, +ty: S.Atom, +i: S.Value, +e: G.Env) ->
  {G.execute(G.descend(k,0n,root_body(answers,ps,ts,hs)),root_env(answers,l,record(ps,ts,hs),S.Good{ty},i,e),S.Exact{}) == rounds(k,ps,ts,hs,i) : S.Value}:
  match k:
    case 0n: {==}
    case 1n+ +n:
      +m = root_env(answers,l,record(ps,ts,hs),S.Good{ty},i,e)
      +next = S.calculate(S.Plus{},False{},S.Exact{},i,S.word(1n))
      %root_raw_rounds(answers,n,l,ps,ts,hs,ty,next,m) :
        {G.execute(G.descend(1n+n,0n,root_body(answers,ps,ts,hs)),m,S.Exact{}) ==
          S.choose(S.binary(S.SignedLt{},S.Exact{},i,S.length(S.table(ts))),S.choose(fit(ps,ts,hs,i),S.seq(next,_),S.bit(False{})),S.bit(True{})) : S.Value}
      %root_raw_nodes(1n+S.rows(ps),ps,ts,hs,col(ts,i,4n),m,G.descend(n,0n,root_body(answers,ps,ts,hs)),{==}) :
        {G.execute(G.descend(1n+n,0n,root_body(answers,ps,ts,hs)),m,S.Exact{}) ==
          S.choose(S.binary(S.SignedLt{},S.Exact{},i,S.length(S.table(ts))),S.choose(type_fits(ts,i,_),
            S.seq(next,G.execute(G.descend(n,0n,root_body(answers,ps,ts,hs)),root_env(answers,l,record(ps,ts,hs),S.Good{ty},next,m),S.Exact{})),S.bit(False{})),S.bit(True{})) : S.Value}
      {==}

def root_l(+b: Bool, +flags: List<&2,Nat>) -> S.Atom:
  S.Field{134n,S.Bit{b},S.Field{307n,S.View{0n,S.count(flags),flags},S.EmptyRecord{}}}

def inner_request(+ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>, +w: Nat) -> S.Value:
  willing(Cmp.is_lt(Z.compare(w,0n)),Cmp.is_lt(Z.compare(w,S.rows(ts))),Nat.is_lt(w,S.rows(ts)),
    S.cell(S.row_at(ts,w),0n),rounds(1n+S.rows(ts),ps,ts,hs,S.word(0n)))

def initial(+answers: S.Atom, +ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>,
            +b: Bool, +flags: List<&2,Nat>, +w: Nat) -> G.Env:
  G.Bind{512n,S.Good{answers},probe_env(record(ps,ts,hs),b,flags,S.word(w))}

def root_request(+answers: S.Atom, +ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>,
                 +b: Bool, +flags: List<&2,Nat>, +w: Nat) ->
  {G.eval(Requires.entry(),initial(answers,ps,ts,hs,b,flags,w),S.Exact{}) ==
    probe_wants(Cmp.is_lt(Z.compare(w,0n)),b,Cmp.is_lt(Z.compare(w,S.count(flags))),
                Nat.is_lt(w,S.count(flags)),inner_request(ps,ts,hs,w)) : S.Value}:
  +m = initial(answers,ps,ts,hs,b,flags,w)
  %root_raw_rounds(answers,1n+S.rows(ts),root_l(b,flags),ps,ts,hs,S.Word{w},S.word(0n),m) :
    {G.eval(Requires.entry(),m,S.Exact{}) ==
      probe_wants(Cmp.is_lt(Z.compare(w,0n)),b,Cmp.is_lt(Z.compare(w,S.count(flags))),
                  Nat.is_lt(w,S.count(flags)),
                  willing(Cmp.is_lt(Z.compare(w,0n)),Cmp.is_lt(Z.compare(w,S.rows(ts))),Nat.is_lt(w,S.rows(ts)),S.cell(S.row_at(ts,w),0n),_)) : S.Value}
  {==}


def supplied(+ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>, +w: Nat, +answers: S.Atom) -> Bool:
  S.answer_bit(S.recall(answers,S.Pair{S.Field{4n,S.Table{ps},S.Field{5n,S.Table{ts},S.Field{21n,S.Table{hs},S.EmptyRecord{}}}},S.Pair{S.Word{w},S.EmptyRecord{}}}))

def chosen(+b: Bool, +flags: List<&2,Nat>, +w: Nat, +miss: S.Value) -> S.Value:
  probe_branch(Cmp.is_lt(Z.compare(w,0n)),b,Cmp.is_lt(Z.compare(w,S.count(flags))),probe_fetch(flags,w),miss)

def query(+ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>,
          +b: Bool, +flags: List<&2,Nat>, +w: Nat, +answers: S.Atom) -> S.Value:
  chosen(b,flags,w,S.bit(supplied(ps,ts,hs,w,answers)))

def called(+ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>,
           +b: Bool, +flags: List<&2,Nat>, +w: Nat, +answers: S.Atom) -> S.Value:
  G.eval(held_entry(),G.Bind{4n,S.word(w),G.Bind{3n,record(ps,ts,hs),G.Bind{512n,S.Good{answers},
    probe_env(record(ps,ts,hs),b,flags,S.word(w))}}},S.Exact{})

def checked(+ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>,
            +b: Bool, +flags: List<&2,Nat>, +w: Nat, +answers: S.Atom) -> S.Value:
  chosen(b,flags,w,S.choose(called(ps,ts,hs,b,flags,w,answers),S.bit(supplied(ps,ts,hs,w,answers)),S.Fault{}))

def named_model(+ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>,
                +b: Bool, +flags: List<&2,Nat>, +w: Nat, +answers: S.Atom) ->
  {M.run(ps,ts,hs,b,flags,w,answers) == S.predicate(query(ps,ts,hs,b,flags,w,answers)) : Maybe<&2,Bool>}:
  {==}

def named_plain(+ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>,
                +b: Bool, +flags: List<&2,Nat>, +w: Nat, +answers: S.Atom) ->
  {G.eval(C.tree(),C.inputs(ps,ts,hs,b,flags,w,answers),S.Exact{}) == query(ps,ts,hs,b,flags,w,answers) : S.Value}:
  {==}

def named_checked(+ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>,
                  +b: Bool, +flags: List<&2,Nat>, +w: Nat, +answers: S.Atom) ->
  {G.eval(Checks.enforce(C.tree(),Requires.rules()),C.inputs(ps,ts,hs,b,flags,w,answers),S.Exact{}) ==
    checked(ps,ts,hs,b,flags,w,answers) : S.Value}:
  {==}

# The reply is used only when the type flags miss. Any Boolean reply
# works. The module check matches its question and guard to life_holds.
def missed(+v: Bool, +test: S.Value, called_ok: {test == S.bit(True{}) : S.Value}) ->
  Agrees(S.bit(v),S.choose(test,S.bit(v),S.Fault{})):
  %Equal.sym(S.Value,test,S.bit(True{}),called_ok) :
    Agrees(S.bit(v),S.choose(_,S.bit(v),S.Fault{}))
  fixed_bit(v)

def answered(+ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>,
             +b: Bool, +flags: List<&2,Nat>, +w: Nat, +answers: S.Atom,
             ok: {G.eval(Requires.entry(),C.inputs(ps,ts,hs,b,flags,w,answers),S.Exact{}) == S.bit(True{}) : S.Value}) ->
  Agrees(query(ps,ts,hs,b,flags,w,answers),checked(ps,ts,hs,b,flags,w,answers)):
  +start = probe_env(record(ps,ts,hs),b,flags,S.word(w))
  +gate = G.eval(Requires.entry(),initial(answers,ps,ts,hs,b,flags,w),S.Exact{})
  +neg = Cmp.is_lt(Z.compare(w,0n))
  +below = Cmp.is_lt(Z.compare(w,S.count(flags)))
  +inside = Nat.is_lt(w,S.count(flags))
  +tail = inner_request(ps,ts,hs,w)
  +want = probe_wants(neg,b,below,inside,tail)
  +read = supplied(ps,ts,hs,w,answers)
  +valid = called(ps,ts,hs,b,flags,w,answers)
  probe_agreement(neg,b,below,inside,probe_fetch(flags,w),tail,S.bit(read),S.choose(valid,S.bit(read),S.Fault{}),
    Equal.trans(S.Value,want,gate,S.bit(True{}),Equal.sym(S.Value,gate,want,root_request(answers,ps,ts,hs,b,flags,w)),ok),
    yes => probe_byte(flags,w,yes),
    ask => missed(read,valid,Equal.trans(S.Value,valid,tail,S.bit(True{}),request(answers,start,ps,ts,hs,w),ask)))

def translation(+ps: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +hs: List<&2,List<&2,Nat>>,
                +b: Bool, +flags: List<&2,Nat>, +w: Nat, +answers: S.Atom) ->
  {M.run(ps,ts,hs,b,flags,w,answers) == S.predicate(G.eval(C.tree(),C.inputs(ps,ts,hs,b,flags,w,answers),S.Exact{})) : Maybe<&2,Bool>}:
  +q = query(ps,ts,hs,b,flags,w,answers)
  +plain = G.eval(C.tree(),C.inputs(ps,ts,hs,b,flags,w,answers),S.Exact{})
  %Equal.sym(S.Value,plain,q,named_plain(ps,ts,hs,b,flags,w,answers)) :
    {M.run(ps,ts,hs,b,flags,w,answers) == S.predicate(_) : Maybe<&2,Bool>}
  named_model(ps,ts,hs,b,flags,w,answers)

def boolean(+v: S.Value, a: Answer(v)) -> (&b: Bool -> {S.predicate(v) == Some{b} : Maybe<&2,Bool>}):
  (+b,same) = a
  (b,%Equal.sym(S.Value,v,S.bit(b),same) : {S.predicate(_) == Some{b} : Maybe<&2,Bool>}
    {==})

def same_result(+a: S.Value, +b: S.Value, result: Agrees(a,b)) -> {b == a : S.Value}:
  (_,same) = result
  same

def determined(+m: Maybe<&2,Bool>, +q: S.Value, +a: S.Value,
               same: {m == S.predicate(q) : Maybe<&2,Bool>}, result: Agrees(q,a)) ->
  (&b: Bool -> {m == Some{b} : Maybe<&2,Bool>}):
  (answer,_) = result
  %Equal.sym(Maybe<&2,Bool>,m,S.predicate(q),same) :
    (&b: Bool -> {_ == Some{b} : Maybe<&2,Bool>})
  boolean(q,answer)

def Laws.defined(p0,p1,p2,p3,p4,p5,p6,ok):
  +p0 = p0
  +p1 = p1
  +p2 = p2
  +p3 = p3
  +p4 = p4
  +p5 = p5
  +p6 = p6
  determined(M.run(p0,p1,p2,p3,p4,p5,p6),query(p0,p1,p2,p3,p4,p5,p6),checked(p0,p1,p2,p3,p4,p5,p6),
             named_model(p0,p1,p2,p3,p4,p5,p6),answered(p0,p1,p2,p3,p4,p5,p6,ok))

def Safety.total(p0,p1,p2,p3,p4,p5,p6,ok):
  Laws.defined(p0,p1,p2,p3,p4,p5,p6,ok)

# With a prepared flag for row zero, the program tables and reply list can be empty.
def Safety.satisfiable():
  ([],([],([],(True{},([2n],(0n,(S.EmptyRecord{},{==})))))))

def Safety.calls(p0,p1,p2,p3,p4,p5,p6,ok):
  +p0 = p0
  +p1 = p1
  +p2 = p2
  +p3 = p3
  +p4 = p4
  +p5 = p5
  +p6 = p6
  +q = query(p0,p1,p2,p3,p4,p5,p6)
  +a = checked(p0,p1,p2,p3,p4,p5,p6)
  +e = C.inputs(p0,p1,p2,p3,p4,p5,p6)
  +actual = G.eval(Checks.enforce(C.tree(),Requires.rules()),e,S.Exact{})
  +plain = G.eval(C.tree(),e,S.Exact{})
  match_call = same_result(q,a,answered(p0,p1,p2,p3,p4,p5,p6,ok))
  Equal.trans(S.Value,actual,q,plain,
    Equal.trans(S.Value,actual,a,q,named_checked(p0,p1,p2,p3,p4,p5,p6),match_call),
    Equal.sym(S.Value,plain,q,named_plain(p0,p1,p2,p3,p4,p5,p6)))
