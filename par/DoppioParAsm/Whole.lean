import ConLecheX86.F2.Prove.F9.MemoView
import ConLecheX86.Hand.F2.Prove.F9.RiseStepAt
import ConLecheX86.Hand.F2.Prove.F9.StartStepAt
import DoppioParAsm.Facts
import DoppioParAsm.RecStep
import DoppioParAsm.View
import DoppioParAsm.WorkerFold

/-!
# `drv_fold` of a worker, at the release's view of memory

`drvFold_whole`: the theorem `drvFold_worker` at the release's view (`armsWhole`, at any memory map), its model
(`theCheckerM3RAtU5R`) and its flush (`theFlushCMAt`). What was asked of the view, of the flush and of the cursor for a
recorded declaration is proved here. What is left as a hypothesis is

* where the four texts lie: the new `decl_kind`, and the release's `decl_gate`, `decl_step`, `drv_fold`;
* the contracts that the release proves for the other routines (`hgate` is `decl_gate` from `decl_kind`: `declGate_cnt`,
  `gate_restrict_cnt`), and three facts of the release's own composition (`DeclFacts2At`, `GateBelow`, the outer areas'
  `OuterKeep` and `OuterWords`).

The end is `RangeFold` with `recordM3R`: the very fold of `WorkerFold` in `par/DoppioParModel/Worker.lean`.
-/

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLeche ConLecheX86.Model ConLecheX86.Model.Arms ConLecheX86.Link
open ConLecheX86.F2.Prove.F9.Arms ConLecheX86.F2.Prove.F9.Arms.WholeM
open ConLecheX86.F2.Prove.F9.IfaceWhole
open ConLecheX86.F2.Prove.F9.IfaceWholeAt (ifaceWholeMapAtR initOf)
open ConLecheX86.F2.Prove.F9.IfaceWholeM (ifaceWholeR)
open ConLecheX86.F2.Prove.F9.FlushInst
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)
open ConLecheX86.F2.Compose.OuterCap (theOuterCM)
open ConLecheX86.Prove.F9.Decl
open ConLecheX86.Prove.F9.ArmX (withTbl kindXC gateXC stepXC)
open ConLecheX86.F2.Prove.F9.FlushR (flushCR)

namespace Doppio.Par

variable [XHost] (M : LMap) {L2 : Lim2}

/-- An arms' view with another front (the part of the checker that parses; no field of the view reads it). -/
def withFrontR (A : ArmsIR) (f : ByteArray → ByteArray → Except Exit (DS A.C × List DeclH)) : ArmsIR :=
  { A with front := f }

/-- A record's view does not read the front. -/
theorem recView_front {A : ArmsIR} (f : ByteArray → ByteArray → Except Exit (DS A.C × List DeclH)) (h : RecView A) :
    RecView (withFrontR A f) := ⟨h.word, h.mark⟩

/-- The release's arms at the front that starts from the map `M` (as `ifaceWholeMapAtR` has it). -/
noncomputable def armsTwin (O : Outer L2) {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat} {preB : ByteArray}
    (L : IfaceWholeLawsR L2 rd room cap preB) : ArmsIR :=
  withFrontR (armsWhole M O L) (frontHF2 (CW L2) rd room cap preB Prep.prepH (initOf M))

section
variable (O : Outer L2) {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat} {preB : ByteArray}
  (L : IfaceWholeLawsR L2 rd room cap preB)

theorem armsTwin_toIface : (armsTwin M O L).toIface = ifaceWholeMapAtR M O L := rfl

theorem armsTwin_recA : recA (armsTwin M O L) = recordM3R L2 := rfl

theorem armsTwin_atDecl : AtDeclR (armsTwin M O L) := fun _ _ => rfl

theorem recView_twin (hO : OuterKeep O) : RecView (armsTwin M O L) := recView_front _ (recView_whole M O L hO)

end

/-- **`drv_fold` with `lo` in the counter runs a worker's fold**, at the release's view, model and flush. -/
theorem drvFold_whole (F11 Front : Outer L2) (Lw : Nat) {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat}
    {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB) (DFA : DeclFacts2At M L2) (hGb : GateBelow L2)
    (hO : OuterKeep (theOuterCM F11 Front M Lw)) (hOw : OuterWords (theOuterCM F11 Front M Lw))
    -- the texts
    {k1 k3 k4 : Nat} (hk1 : XInfixAt kindCode k1) (hk3 : XInfixAt Step.code k3)
    (hk4 : XInfixAt ConLecheX86.F2.Cap16.DrvFoldR.codeR k4)
    -- the release's contracts
    (ha : Kind.ArmsX (ifaceWholeMapAtR M (theOuterCM F11 Front M Lw) L) 0)
    (hI2 : (installCR (armsTwin M (theOuterCM F11 Front M Lw) L) 2).Meets 0 (Kraken.Labels.label! "env_install_defn"))
    (hI3 : (installCR (armsTwin M (theOuterCM F11 Front M Lw) L) 3).Meets 0 (Kraken.Labels.label! "env_install_thm"))
    (hI4 : (installCR (armsTwin M (theOuterCM F11 Front M Lw) L) 4).Meets 0
      (Kraken.Labels.label! "env_install_opaque"))
    (hgate : ∀ hb : BasisStable (ifaceWholeMapAtR M (theOuterCM F11 Front M Lw) L) (recordM3R L2),
      (kindXC (cntI (ifaceWholeMapAtR M (theOuterCM F11 Front M Lw) L) (recordM3R L2) hb) none).Meets 0
        (Kraken.Labels.label! "decl_kind") →
      (gateXC (cntI (ifaceWholeMapAtR M (theOuterCM F11 Front M Lw) L) (recordM3R L2) hb)).Meets 0
        (Kraken.Labels.label! "decl_gate"))
    (hbasis : (basisC (ifaceWholeMapAtR M (theOuterCM F11 Front M Lw) L)).Meets 0
      (Kraken.Labels.label! "basis_names_ok"))
    (hfactsV : (factsC (ifaceWholeMapAtR M (theOuterCM F11 Front M Lw) L)).Meets 0 (Kraken.Labels.label! "env_facts_ok"))
    (hfactsR : ∀ hb, (factsC (recI (ifaceWholeMapAtR M (theOuterCM F11 Front M Lw) L) (recordM3R L2) hb)).Meets 0
      (Kraken.Labels.label! "env_facts_ok"))
    (hflush : (flushCR (ifaceWholeMapAtR M (theOuterCM F11 Front M Lw) L) (theFlushCMAt M F11 Front Lw L DFA)).Meets 0
      (Kraken.Labels.label! "cap_flush")) :
    (withTbl (rangeFoldC (ifaceWholeMapAtR M (theOuterCM F11 Front M Lw) L) (recordM3R L2)
      (theFlushCMAt M F11 Front Lw L DFA))).Meets 0 (Kraken.Labels.label! "drv_fold") := by
  have hb := basisStable_whole M (theOuterCM F11 Front M Lw) L
  have hcnt : (stepXC (cntI (ifaceWholeMapAtR M (theOuterCM F11 Front M Lw) L) (recordM3R L2) hb)).Meets 0
      (Kraken.Labels.label! "decl_step") :=
    declStep_cnt (ifaceWholeMapAtR M (theOuterCM F11 Front M Lw) L) (recordM3R L2) hb hk3
      (hgate hb (declKind_cnt (A := armsTwin M (theOuterCM F11 Front M Lw) L) hk1 ha
        (armsTwin_atDecl M (theOuterCM F11 Front M Lw) L) (recView_twin M (theOuterCM F11 Front M Lw) L hO) hI2 hI3 hI4))
      hbasis hfactsV (hfactsR hb)
  exact drvFold_range (ifaceWholeMapAtR M (theOuterCM F11 Front M Lw) L) (recordM3R L2) hb
    (theFlushCMAt M F11 Front Lw L DFA)
    (recFacts_whole M (theOuterCM F11 Front M Lw) L hGb DFA _ _ _ (fun _ _ _ _ h => h.1))
    (theMemoCMAt M F11 Front Lw L DFA)
    (Cu := ConLecheX86.F2.Prove.F9.Cur.CuAt M F11 Front Lw L) 
    ⟨fun h => ConLecheX86.F2.Prove.F9.Cur.CuAt.ok M F11 Front Lw L h,
      fun h hc => ConLecheX86.F2.Prove.F9.Cur.CuAt.start M F11 Front Lw L h hc,
      fun _ _ _ _ _ _ _ _ _ hd hl _ _ hc hs hg => ConLecheX86.F2.Prove.F9.Cur.CuAt.step M F11 Front Lw L DFA hd hl hc hs hg,
      fun _ _ _ _ hc hF => ConLecheX86.F2.Prove.F9.Cur.CuAt.flush M F11 Front Lw L DFA hc hF⟩
    (recCur_whole M F11 Front Lw L DFA) (startAt M F11 Front Lw L hOw DFA) (riseAt M F11 Front Lw L hOw DFA) hk4 hcnt hflush

#print axioms drvFold_whole

end Doppio.Par
