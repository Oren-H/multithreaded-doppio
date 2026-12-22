module

public import ConLecheX86.M3a.RedBase
public import ConLecheX86.M3a.InstList
public import ConLecheX86.M3a.Lift
public import ConLecheX86.M3a.Abstract

@[expose] public section

namespace ConLecheX86.Model

open ConLeche

/-- The per-call memo on every compound node. -/
def memoAlways : MemoPolicy := fun _ _ => true

/-- `inst1M e v d` = `Expr.instantiate1C e v d`. -/
@[inline] def inst1H (e v : Handle) (d : Nat := 0) : RM Handle := Red.inst1 e v d

/-- `instListRevM e vs d` = `Expr.instantiateRev e vs d`. -/
@[inline] def instListRevH (e : Handle) (vs : Array Handle) (d : Nat := 0) : RM Handle :=
  Red.instRev e vs d

/-- `Expr.instantiateRevRange e vs s n d`. -/
@[inline] def instRevRangeH (e : Handle) (vs : Array Handle) (s n : Nat) (d : Nat := 0) : RM Handle :=
  Red.instRevRange e vs s n d

def instListH (e : Handle) (vs : List Handle) (d : Nat := 0) : RM Handle := do
  if lbrCut (← get).store e d then pure e
  else Red.runW (instListW memoAlways · e vs.toArray d)

/-- `abstract1M e d` = `Expr.abstract1C e d k`. -/
@[inline] def abstract1H (e : Handle) (d : Nat) (k : Nat := 0) : RM Handle :=
  Red.runW (abs1W memoAlways · e d k)

/-- `abstractRangeM e d k` = `Expr.abstractRangeC e d k c`. -/
@[inline] def abstractRangeH (e : Handle) (d k : Nat) (c : Nat := 0) : RM Handle :=
  Red.runW (absRangeW memoAlways · e d k c)

/-- `Expr.liftLooseBVarsC amount e c`. -/
@[inline] def liftH (amount : Nat) (e : Handle) (c : Nat := 0) : RM Handle :=
  Red.runW (liftLBW memoAlways · amount e c)

/-- `Expr.instantiateLiftC e vs d`. -/
@[inline] def instLiftH (e : Handle) (vs : List Handle) (d : Nat := 0) : RM Handle :=
  Red.runW (instLiftW memoAlways · e vs.toArray d)

/-- `Expr.getAppFn`. -/
@[inline] def getAppFnH (e : Handle) : RM Handle := Red.appFn e

/-- `Expr.getAppArgsC` (outermost last). -/
@[inline] def getAppArgsH (e : Handle) : RM (List Handle) := Red.appArgs e

/-- `iotaNumArgs e 0`. -/
@[inline] def getAppNumArgsH (e : Handle) : RM Nat := Red.numArgs e

/-- `mkAppNM f args` = `Expr.mkAppN f args`. -/
@[inline] def mkAppNH (f : Handle) (args : List Handle) : RM Handle := Red.mkAppN f args

end ConLecheX86.Model
