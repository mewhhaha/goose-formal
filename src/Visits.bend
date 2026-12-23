import Base
import ./Semantics.bend as S
import ./Token.bend as Tk

# Lemmas about the rows that a query with a depth limit can visit. A
# proof that follows the query's calls asks for these facts one step at
# a time, and only where the query follows the link.
def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Flag(b: Bool) -> Type:
  match b:
    case True{}: Unit
    case False{}: Empty

def never(ok: Yes(False{})) -> Empty:
  %Equal.sym(Bool,False{},True{},ok) : Flag(_)
  Unit{}

def first(+a: Bool,+b: Bool,ok: Yes(Bool.and(a,b))) -> Yes(a):
  match a:
    case True{}: {==}
    case False{}: Empty.absurd(Yes(False{}),never(ok))

def second(+a: Bool,+b: Bool,ok: Yes(Bool.and(a,b))) -> Yes(b):
  match a:
    case True{}: ok
    case False{}: Empty.absurd(Yes(b),never(ok))

def Sound(+o: Bool,+n: Nat,+es: List<&2,S.Route>,+r: S.Value,at: S.Place) -> Data:
  Yes(S.walked(o,n,es,es,r,at))

def nowhere(+o: Bool,n: Nat,+es: List<&2,S.Route>,+todo: List<&2,S.Route>,+r: S.Value,ok: Yes(S.walked(o,n,todo,es,r,S.Missing{}))) -> Empty:
  match n todo:
    case 0n Nil{}: never(ok)
    case 0n S.Route{_,_,_} <> _: never(ok)
    case 1n+_ Nil{}: never(ok)
    case 1n+_ S.Route{_,_,_} <> _: never(ok)

def lost(+o: Bool,+n: Nat,+es: List<&2,S.Route>,+r: S.Value,steps: List<&2,S.Step>,+returns: Bool,
         ok: Sound(o,n,es,r,S.travel(steps,r,returns,S.Missing{}))) -> Empty:
  match steps:
    case Nil{}: nowhere(o,n,es,es,r,ok)
    case S.Step{_,_,_} <> _: nowhere(o,n,es,es,r,ok)
    case S.Need{_,_,_} <> _: nowhere(o,n,es,es,r,ok)

# A step ends or finds a row.
def linked(+o: Bool,+n: Nat,+es: List<&2,S.Route>,+r: S.Value,+steps: List<&2,S.Step>,+returns: Bool,
           +neg: Bool,+inside: Bool,+i: Nat,+row: List<&2,Nat>,
           ok: Sound(o,n,es,r,S.travel(steps,r,returns,S.landing(neg,inside,i,row)))) -> Yes(Bool.or(neg,inside)):
  match neg inside:
    case True{} _: {==}
    case False{} True{}: {==}
    case False{} False{}: Empty.absurd(Yes(False{}),lost(o,n,es,r,steps,returns,ok))

# The rest of a path, from the row that a step finds.
def onward(+o: Bool,+n: Nat,+es: List<&2,S.Route>,+r: S.Value,+steps: List<&2,S.Step>,+returns: Bool,
           +neg: Bool,+inside: Bool,+i: Nat,+row: List<&2,Nat>,no: {neg == False{} : Bool},on: Yes(inside),
           ok: Sound(o,n,es,r,S.travel(steps,r,returns,S.landing(neg,inside,i,row)))) ->
  Sound(o,n,es,r,S.travel(steps,r,returns,S.Found{i,row})):
  match neg inside:
    case False{} True{}: ok
    case False{} False{}: Empty.absurd(Sound(o,n,es,r,S.travel(steps,r,returns,S.Found{i,row})),never(on))
    case True{} _: Empty.absurd(Sound(o,n,es,r,S.travel(steps,r,returns,S.Found{i,row})),never(Equal.sym(Bool,True{},False{},no)))

# A path that returns ends where its last step does.
def back(+o: Bool,+n: Nat,+es: List<&2,S.Route>,+r: S.Value,+at: S.Place,ok: Sound(o,n,es,r,S.travel(Nil{},r,True{},at))) -> Sound(o,n,es,r,at):
  match at:
    case S.Ended{}: ok
    case S.Missing{}: ok
    case S.Found{_,_}: ok

def arrived(+o: Bool,+n: Nat,+es: List<&2,S.Route>,+r: S.Value,+neg: Bool,+inside: Bool,+i: Nat,+row: List<&2,Nat>,
            ok: Sound(o,n,es,r,S.landing(neg,inside,i,row))) -> Yes(Bool.or(neg,inside)):
  match neg inside:
    case True{} _: {==}
    case False{} True{}: {==}
    case False{} False{}: Empty.absurd(Yes(False{}),nowhere(o,n,es,es,r,ok))

def present(+o: Bool,+n: Nat,+es: List<&2,S.Route>,+r: S.Value,+neg: Bool,+inside: Bool,+i: Nat,+row: List<&2,Nat>,
            no: {neg == False{} : Bool},on: Yes(inside),ok: Sound(o,n,es,r,S.landing(neg,inside,i,row))) -> Sound(o,n,es,r,S.Found{i,row}):
  match neg inside:
    case False{} True{}: ok
    case False{} False{}: Empty.absurd(Sound(o,n,es,r,S.Found{i,row}),never(on))
    case True{} _: Empty.absurd(Sound(o,n,es,r,S.Found{i,row}),never(Equal.sym(Bool,True{},False{},no)))

def taken(+o: Bool,+n: Nat,+es: List<&2,S.Route>,+r: S.Value,+steps: List<&2,S.Step>,+returns: Bool,+at: S.Place,+gate: Bool,on: Yes(gate),
          ok: Sound(o,n,es,r,S.depart(gate,steps,r,returns,at))) -> Sound(o,n,es,r,S.travel(steps,r,returns,at)):
  match gate:
    case True{}: ok
    case False{}: Empty.absurd(Sound(o,n,es,r,S.travel(steps,r,returns,at)),never(on))

# The two halves of a condition on the depth and the visited rows.
def deep(a: Bool,+b: Bool,ok: {S.choose(S.bit(a),S.bit(b),S.bit(False{})) == S.bit(True{}) : S.Value}) -> Yes(a):
  match a:
    case True{}: {==}
    case False{}: Empty.absurd(Yes(False{}),Tk.yes(S.bit(False{}),ok))

def visited(a: Bool,b: Bool,ok: {S.choose(S.bit(a),S.bit(b),S.bit(False{})) == S.bit(True{}) : S.Value}) -> Yes(b):
  match a b:
    case _ True{}: {==}
    case True{} False{}: Empty.absurd(Yes(False{}),Tk.yes(S.bit(False{}),ok))
    case False{} False{}: Empty.absurd(Yes(False{}),Tk.yes(S.bit(False{}),ok))

# A step that needs its link selects a row, and the path goes on from it.
def selects(+o: Bool,+n: Nat,+es: List<&2,S.Route>,+r: S.Value,+steps: List<&2,S.Step>,+returns: Bool,
            +neg: Bool,+inside: Bool,+i: Nat,+row: List<&2,Nat>,
            ok: Sound(o,n,es,r,S.travel(steps,r,returns,S.needed(S.landing(neg,inside,i,row))))) -> Yes(inside):
  match neg inside:
    case _ True{}: {==}
    case True{} False{}: Empty.absurd(Yes(False{}),lost(o,n,es,r,steps,returns,ok))
    case False{} False{}: Empty.absurd(Yes(False{}),lost(o,n,es,r,steps,returns,ok))

def leads(+o: Bool,+n: Nat,+es: List<&2,S.Route>,+r: S.Value,+steps: List<&2,S.Step>,+returns: Bool,
          +neg: Bool,+inside: Bool,+i: Nat,+row: List<&2,Nat>,
          ok: Sound(o,n,es,r,S.travel(steps,r,returns,S.needed(S.landing(neg,inside,i,row))))) ->
  Sound(o,n,es,r,S.travel(steps,r,returns,S.Found{i,row})):
  match neg inside:
    case False{} True{}: ok
    case False{} False{}: Empty.absurd(Sound(o,n,es,r,S.travel(steps,r,returns,S.Found{i,row})),lost(o,n,es,r,steps,returns,ok))
    case True{} _: Empty.absurd(Sound(o,n,es,r,S.travel(steps,r,returns,S.Found{i,row})),lost(o,n,es,r,steps,returns,ok))
