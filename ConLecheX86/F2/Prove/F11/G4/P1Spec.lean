import ConLecheX86.Prove.F11.GenView
import ConLecheX86.F2.Prove.F11.G4Callees
import X86WP.Heap.Store
import ConLecheX86.M4b.GenRec
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.TierCall
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KFacts
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.Prove.F11.G4.P1Spec

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Model ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.Prove.F7
open_if_ns ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.F11.G4.P1
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.G4 ConLecheX86.Prove.F11.G4.P1

open_if_ns ConLecheX86.F2.Prove.F11

/-! ## Owned u32 lists (what a leaf makes in the room) -/

/-! ## `ib_gen_get_d` -/

variable [XHost]

variable (T : TierI)

/-- **The contract of `ib_gen_get_d`**: M4b's `exprGetD xs i` at `T.I`. -/
def getDC (nb : Nat) : Contract (IArgs T GetDA) :=
  ibC T (getDSig nb) (fun x _ => @exprGetDF2 RState T.I x.xs x.i)

/-! ## `ib_gen_binders` -/

/-- **The contract of `ib_gen_binders`**: M4b's `xs.mapM classBinder` (= `xs.mapM g.binder`) at `T.I`. -/
def bindC : Contract (IArgs T BindA) :=
  ibC T bindSig (fun x _ => @List.mapM (AM RState) _ Handle Handle (@classBinder RState T.I) x.xs)

/-! ## `ib_gen_slot_var` -/

/-- **The contract of `ib_gen_slot_var`**: M4b's `g.slotVar s` at `T.I`. -/
def slotVarC (nm : Nat) : Contract (IArgs T GA) :=
  ibC T (slotVarSig nm) (fun x _ => @ClassGen.slotVarF2 RState T.I x.g x.n)

/-! ## `ib_gen_mot_var` -/

/-- **The contract of `ib_gen_mot_var`**: M4b's `g.motVar c` at `T.I`. -/
def motVarC (ns : Nat) : Contract (IArgs T GA) :=
  ibC T (motVarSig ns) (fun x _ => @ClassGen.motVarF2 RState T.I x.g x.n)

/-! ## `ib_tmaj_at` -/

/-- **The contract of `ib_tmaj_at`**: M4b's `targetMajorAt ms c` at `T.I`. -/
def tmajAtC (nm : Nat) : Contract (IArgs T TmA) :=
  ibC T (tmajAtSig nm) (fun x _ => @targetMajorAtF2 RState T.I x.ms x.c)

end ConLecheX86.F2.Prove.F11.G4.P1
