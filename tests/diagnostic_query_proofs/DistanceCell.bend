import Base
import ./DistanceSave.bend as U
import ./Semantics.bend as S
import ./DistanceCells.bend as C
import ./DistanceLetter.bend as L
import ./DistanceCandidate.bend as D
import ./DistanceChoice.bend as T

# i and j are the zero-based positions of the characters. The arithmetic
# table indices in the model are one-based, leaving room for row zero.
def value(a: List<&2,List<&2,Nat>>,b: List<&2,List<&2,Nat>>,c: List<&2,List<&2,Nat>>,
          +ys: List<&2,Nat>,i: Nat,+j: Nat,+ca: Nat,prior: Nat) -> Nat:
  +cb = L.at(ys,j)
  T.extra(a,j,D.diagonal(b,j,c,Nat.is_eq(ca,cb)),L.cross(i,j,ca,prior,cb,ys))

def bounded(+n: Nat,+a: List<&2,List<&2,Nat>>,+b: List<&2,List<&2,Nat>>,+c: List<&2,List<&2,Nat>>,
            +ys: List<&2,Nat>,+i: Nat,+j: Nat,+ca: Nat,+prior: Nat,
            cols: {Nat.is_lt(1n+j,65n) == True{} : Bool},wb: {S.rows(b) == 65n : Nat},
            vb: {C.valid(n,b) == True{} : Bool}) ->
  {Nat.is_lt(value(a,b,c,ys,i,j,ca,prior),2n+n) == True{} : Bool}:
  +cb = L.at(ys,j)
  +same = Nat.is_eq(ca,cb)
  T.bounded(a,j,D.diagonal(b,j,c,same),2n+n,L.cross(i,j,ca,prior,cb,ys),
    D.limited(n,b,j,c,same,vb,wb,cols))

def continue(+v:S.Value,+x:Nat,+goal:S.Value,f:@+w:S.Value -> S.Value,
             init:{v == S.word(x) : S.Value},done:{f(S.word(x)) == goal : S.Value}) ->
  {S.bind(v,f) == goal : S.Value}:
  %Equal.sym(S.Value,v,S.word(x),init) : {S.bind(_,f) == goal : S.Value}
  done

def finish(+n:Nat,+a:List<&2,List<&2,Nat>>,+i:Nat,+j:Nat,+x:Nat,+y:Nat,+z:Nat,+ys:List<&2,Nat>,
           +old:Nat,+next:U.Pending(),+gate:S.Value,inside:{Nat.is_lt(1n+j,65n) == True{} : Bool},
           small:{Nat.is_lt(n,129n) == True{} : Bool},wa:{S.rows(a) == 65n : Nat},
           va:{C.valid(n,a) == True{} : Bool},bound:{Nat.is_lt(old,131n) == True{} : Bool},
           test:{gate == S.bit(L.cross(i,j,x,y,z,ys)) : S.Value}) ->
  {T.compare(a,L.subtract(1n+j,2n),gate,S.word(old),next) ==
   U.saved(next,S.word(T.extra(a,j,old,L.cross(i,j,x,y,z,ys)))) : S.Value}:
  %Equal.sym(S.Value,gate,S.bit(L.cross(i,j,x,y,z,ys)),test) :
    {T.compare(a,L.subtract(1n+j,2n),_,S.word(old),next) ==
     U.saved(next,S.word(T.extra(a,j,old,L.cross(i,j,x,y,z,ys)))) : S.Value}
  T.branch(n,a,i,j,x,y,z,ys,old,next,inside,small,wa,va,bound)

def combine(+n:Nat,+a:List<&2,List<&2,Nat>>,+b:List<&2,List<&2,Nat>>,+c:List<&2,List<&2,Nat>>,
            +i:Nat,+j:Nat,+x:Nat,+y:Nat,+z:Nat,+ys:List<&2,Nat>,+next:U.Pending(),+gate:S.Value,+same:Bool,
            +inside:{Nat.is_lt(1n+j,65n) == True{} : Bool},+small:{Nat.is_lt(n,129n) == True{} : Bool},
            wa:{S.rows(a) == 65n : Nat},+wb:{S.rows(b) == 65n : Nat},wc:{S.rows(c) == 65n : Nat},
            va:{C.valid(n,a) == True{} : Bool},+vb:{C.valid(n,b) == True{} : Bool},
            vc:{C.valid(1n+n,c) == True{} : Bool},test:{gate == S.bit(L.cross(i,j,x,y,z,ys)) : S.Value}) ->
  {T.initial(L.subtract(1n+j,1n),b,c,S.word(1n+j),S.word(D.price(same)),+v => T.compare(a,L.subtract(1n+j,2n),gate,v,next)) ==
   U.saved(next,S.word(T.extra(a,j,D.diagonal(b,j,c,same),L.cross(i,j,x,y,z,ys)))) : S.Value}:
  +old = D.diagonal(b,j,c,same)
  +end = U.saved(next,S.word(T.extra(a,j,old,L.cross(i,j,x,y,z,ys))))
  %Equal.sym(S.Value,T.initial(L.subtract(1n+j,1n),b,c,S.word(1n+j),S.word(D.price(same)),+v => T.compare(a,L.subtract(1n+j,2n),gate,v,next)),
    T.compare(a,L.subtract(1n+j,2n),gate,S.word(old),next),
    T.offers(n,b,c,j,same,(+v => T.compare(a,L.subtract(1n+j,2n),gate,v,next)),inside,small,wb,wc,vb,vc)) :
    {_ == end : S.Value}
  finish(n,a,i,j,x,y,z,ys,old,next,gate,inside,small,wa,va,T.fits(n,old,D.limited(n,b,j,c,same,vb,wb,inside),small),test)

def bill(+a:List<&2,List<&2,Nat>>,+b:List<&2,List<&2,Nat>>,+c:List<&2,List<&2,Nat>>,
         +j:Nat,+key:S.Value,+prev:S.Value,+gate:S.Value,+fee:S.Value,+same:Bool,+next:U.Pending(),+target:S.Value,
         rate:{fee == S.word(D.price(same)) : S.Value},
         ok:{T.initial(key,b,c,S.word(1n+j),S.word(D.price(same)),
             +v => T.compare(a,prev,gate,v,next)) == target : S.Value}) ->
  {S.bind(fee,+cost => T.initial(key,b,c,S.word(1n+j),cost,
             +v => T.compare(a,prev,gate,v,next))) == target : S.Value}:
  continue(fee,D.price(same),target,(+cost => T.initial(key,b,c,S.word(1n+j),cost,
             +v => T.compare(a,prev,gate,v,next))),rate,ok)

def amount(+ca:Nat,+cb:Nat) ->
  {S.choose(S.binary(S.Eq{},S.Exact{},S.word(ca),S.word(cb)),S.word(0n),S.word(1n)) == S.word(D.price(Nat.is_eq(ca,cb))) : S.Value}:
  L.cost(ca,cb)

def invoice(+n: Nat,+a: List<&2,List<&2,Nat>>,+b: List<&2,List<&2,Nat>>,+c: List<&2,List<&2,Nat>>,
         +ys: List<&2,Nat>,+i: Nat,+j: Nat,+ca: Nat,+prior: Nat,+cb: Nat,+next: U.Pending(),
         +fit: {Nat.is_lt(j,S.count(ys)) == True{} : Bool},rows: {Nat.is_lt(1n+i,65n) == True{} : Bool},
         +cols: {Nat.is_lt(1n+j,65n) == True{} : Bool},+small: {Nat.is_lt(n,129n) == True{} : Bool},
         wa: {S.rows(a) == 65n : Nat},+wb: {S.rows(b) == 65n : Nat},wc: {S.rows(c) == 65n : Nat},
         va: {C.valid(n,a) == True{} : Bool},+vb: {C.valid(n,b) == True{} : Bool},
         vc: {C.valid(1n+n,c) == True{} : Bool}) ->
  {S.bind(S.choose(S.binary(S.Eq{},S.Exact{},S.word(ca),S.word(cb)),S.word(0n),S.word(1n)),
      +cost => T.initial(L.subtract(1n+j,1n),b,c,S.word(1n+j),cost,
             +v => T.compare(a,L.subtract(1n+j,2n),L.matches(L.test(1n+i),L.test(1n+j),ca,prior,S.word(cb),L.read(ys,L.subtract(1n+j,2n))),v,next))) == U.saved(next,S.word(T.extra(a,j,D.diagonal(b,j,c,Nat.is_eq(ca,cb)),L.cross(i,j,ca,prior,cb,ys)))) : S.Value}:
  +same = Nat.is_eq(ca,cb)
  +gate = L.matches(L.test(1n+i),L.test(1n+j),ca,prior,S.word(cb),L.read(ys,L.subtract(1n+j,2n)))
  +fee = S.choose(S.binary(S.Eq{},S.Exact{},S.word(ca),S.word(cb)),S.word(0n),S.word(1n))
  +done = U.saved(next,S.word(T.extra(a,j,D.diagonal(b,j,c,Nat.is_eq(ca,cb)),L.cross(i,j,ca,prior,cb,ys))))
  bill(a,b,c,j,L.subtract(1n+j,1n),L.subtract(1n+j,2n),gate,fee,same,next,done,amount(ca,cb),
      combine(n,a,b,c,i,j,ca,prior,cb,ys,next,gate,same,cols,small,wa,wb,wc,va,vb,vc,
              L.swap(i,j,ca,prior,cb,ys,rows,cols,fit)))

def forward(+a:List<&2,List<&2,Nat>>,+b:List<&2,List<&2,Nat>>,+c:List<&2,List<&2,Nat>>,
            +j:Nat,+ca:Nat,+prior:Nat,+next:U.Pending(),+key:S.Value,+prev:S.Value,+height:S.Value,
            +width:S.Value,+earlier:S.Value,+raw:S.Value,+z:Nat,+target:S.Value,
            init:{raw == S.word(z) : S.Value},
            done:{S.bind(S.choose(S.binary(S.Eq{},S.Exact{},S.word(ca),S.word(z)),S.word(0n),S.word(1n)),
      +cost => T.initial(key,b,c,S.word(1n+j),cost,
             +v => T.compare(a,prev,L.matches(height,width,ca,prior,S.word(z),earlier),v,next))) == target : S.Value}) ->
  {S.bind(raw,+cb => S.bind(S.choose(S.binary(S.Eq{},S.Exact{},S.word(ca),cb),S.word(0n),S.word(1n)),
      +cost => T.initial(key,b,c,S.word(1n+j),cost,
             +v => T.compare(a,prev,L.matches(height,width,ca,prior,cb,earlier),v,next)))) == target : S.Value}:
  %Equal.sym(S.Value,raw,S.word(z),init) :
    {S.bind(_,+cb => S.bind(S.choose(S.binary(S.Eq{},S.Exact{},S.word(ca),cb),S.word(0n),S.word(1n)),
      +cost => T.initial(key,b,c,S.word(1n+j),cost,
             +v => T.compare(a,prev,L.matches(height,width,ca,prior,cb,earlier),v,next)))) == target : S.Value}
  done

def cell(+n: Nat,+a: List<&2,List<&2,Nat>>,+b: List<&2,List<&2,Nat>>,+c: List<&2,List<&2,Nat>>,
         +ys: List<&2,Nat>,+i: Nat,+j: Nat,+ca: Nat,+prior: Nat,+next: U.Pending(),
         +fit: {Nat.is_lt(j,S.count(ys)) == True{} : Bool},rows: {Nat.is_lt(1n+i,65n) == True{} : Bool},
         +cols: {Nat.is_lt(1n+j,65n) == True{} : Bool},+small: {Nat.is_lt(n,129n) == True{} : Bool},
         wa: {S.rows(a) == 65n : Nat},+wb: {S.rows(b) == 65n : Nat},wc: {S.rows(c) == 65n : Nat},
         va: {C.valid(n,a) == True{} : Bool},+vb: {C.valid(n,b) == True{} : Bool},
         vc: {C.valid(1n+n,c) == True{} : Bool}) ->
  {S.bind(L.read(ys,L.subtract(1n+j,1n)),+cb => S.bind(S.choose(S.binary(S.Eq{},S.Exact{},S.word(ca),cb),S.word(0n),S.word(1n)),
      +cost => T.initial(L.subtract(1n+j,1n),b,c,S.word(1n+j),cost,
             +v => T.compare(a,L.subtract(1n+j,2n),L.matches(L.test(1n+i),L.test(1n+j),ca,prior,cb,L.read(ys,L.subtract(1n+j,2n))),v,next)))) == U.saved(next,S.word(T.extra(a,j,D.diagonal(b,j,c,Nat.is_eq(ca,L.at(ys,j))),L.cross(i,j,ca,prior,L.at(ys,j),ys)))) : S.Value}:
  forward(a,b,c,j,ca,prior,next,L.subtract(1n+j,1n),L.subtract(1n+j,2n),L.test(1n+i),L.test(1n+j),
          L.read(ys,L.subtract(1n+j,2n)),L.read(ys,L.subtract(1n+j,1n)),L.at(ys,j),U.saved(next,S.word(T.extra(a,j,D.diagonal(b,j,c,Nat.is_eq(ca,L.at(ys,j))),L.cross(i,j,ca,prior,L.at(ys,j),ys)))),
          L.here(ys,j,fit,cols),invoice(n,a,b,c,ys,i,j,ca,prior,L.at(ys,j),next,fit,rows,cols,small,wa,wb,wc,va,vb,vc))
