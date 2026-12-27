import ConLecheX86.F2.Prove.F9.MemoView
import ConLecheX86.Hand.F2.Prove.F9.RiseStepAt
import ConLecheX86.Hand.F2.Prove.F9.StartStepAt
import DoppioParAsm.Beside
import DoppioParAsm.Facts
import DoppioParAsm.RecStep
import DoppioParAsm.View

/-!
# `rg_drv_fold` of a worker, at the release's view of memory

`drvFold_whole`: `rg_drv_fold` with `lo` in the counter runs `RangeFold` with `recordM3R`, which is the very fold of
`WorkerFold` in `par/DoppioParModel/Worker.lean`, at the release's view (`armsWhole`, over any memory map), its model and
its flush. The run is one in a host where more code than the release's may be executed; the release's contracts are taken
at the release's own host `h`. What was asked of the view, of the flush and of the cursor for a recorded declaration is
proved here. What is left as a hypothesis is

* where three of the texts lie: `rg_decl_kind`, `rg_decl_step`, `rg_drv_fold`;
* `hgate`: that `rg_decl_gate` meets its contract when `rg_decl_kind` does. `declGate_beside` and `gateLift_restrict` in
  `Beside.lean` are the parts of a proof; they are not put together yet;
* the contracts that the release proves for the other routines;
* three facts of the release's own composition (`DeclFacts2At`, `GateBelow`, and the outer areas' `OuterKeep` and
  `OuterWords`).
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

variable (h : XHost) (E : Std.Rco Int64 → Prop) (M : LMap) {L2 : Lim2}

/-- The memo words of the flush, at the wider host. -/
def memoLift {I : Iface} {L : ConLecheX86.Prove.F9.Flush.FlushI I} (K : @ConLecheX86.F2.Prove.F9.FlushR.MemoSplit h I L) :
    @ConLecheX86.F2.Prove.F9.FlushR.MemoSplit (moreCode h E) I L :=
  @ConLecheX86.F2.Prove.F9.FlushR.MemoSplit.mk (moreCode h E) I L
    (@ConLecheX86.F2.Prove.F9.FlushR.MemoSplit.memo h I L K) (@ConLecheX86.F2.Prove.F9.FlushR.MemoSplit.rest h I L K)
    (@ConLecheX86.F2.Prove.F9.FlushR.MemoSplit.vb_memo h I L K)

/-- The release's arms at the wider host, with the front that starts from the map `M` (as `ifaceWholeMapAtR` has it). -/
noncomputable def armsBeside (O : @Outer h L2) {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat} {preB : ByteArray}
    (L : IfaceWholeLawsR L2 rd room cap preB) : @ArmsIR (moreCode h E) :=
  lift h E (@armsWhole h M L2 O rd room cap preB L) (frontHF2 (CW L2) rd room cap preB Prep.prepH (initOf M))

section
variable (O : @Outer h L2) {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat} {preB : ByteArray}
  (L : IfaceWholeLawsR L2 rd room cap preB)

theorem armsBeside_toIface : @ArmsIR.toIface (moreCode h E) (armsBeside h E M O L) = @ifaceWholeMapAtR h M L2 O rd room cap preB L :=
  rfl

theorem armsBeside_recA : @recA (moreCode h E) (armsBeside h E M O L) = recordM3R L2 := rfl

end

/-- **`rg_drv_fold` with `lo` in the counter runs a worker's fold**, at the release's view, model and flush. -/
theorem drvFold_whole (F11 Front : @Outer h L2) (Lw : Nat) {rd : Parse.LineReader} {room : Parse.Room} {cap : Nat}
    {preB : ByteArray} (L : IfaceWholeLawsR L2 rd room cap preB) (DFA : DeclFacts2At M L2) (hGb : GateBelow L2)
    (hO : @OuterKeep h L2 (@theOuterCM h L2 F11 Front M Lw)) (hOw : @OuterWords h L2 (@theOuterCM h L2 F11 Front M Lw))
    -- the texts
    {k1 k3 k4 : Nat} (hk1 : @XInfixAt (moreCode h E) kindCode k1) (hk3 : @XInfixAt (moreCode h E) StepR.code k3)
    (hk4 : @XInfixAt (moreCode h E) FoldR.codeR k4)
    -- the release's contracts, at the release's host
    (ha : @Kind.ArmsX h (@ArmsIR.toIface h (armsWhole M (theOuterCM F11 Front M Lw) L)) 0)
    (hI2 : @Contract.Meets _ h (installCR (armsWhole M (theOuterCM F11 Front M Lw) L) 2) 0
      (Kraken.Labels.label! "env_install_defn"))
    (hI3 : @Contract.Meets _ h (installCR (armsWhole M (theOuterCM F11 Front M Lw) L) 3) 0
      (Kraken.Labels.label! "env_install_thm"))
    (hI4 : @Contract.Meets _ h (installCR (armsWhole M (theOuterCM F11 Front M Lw) L) 4) 0
      (Kraken.Labels.label! "env_install_opaque"))
    (hgate : ∀ hb : BasisStable (ifaceWholeMapAtR M (theOuterCM F11 Front M Lw) L) (recordM3R L2),
      @Contract.Meets _ (moreCode h E) (@kindXC (moreCode h E)
        (cntI (ifaceWholeMapAtR M (theOuterCM F11 Front M Lw) L) (recordM3R L2) hb) none) 0
        (Kraken.Labels.label! "rg_decl_kind") →
      @Contract.Meets _ (moreCode h E) (@gateXC (moreCode h E)
        (cntI (ifaceWholeMapAtR M (theOuterCM F11 Front M Lw) L) (recordM3R L2) hb)) 0
        (Kraken.Labels.label! "rg_decl_gate"))
    (hbasis : @Contract.Meets _ h (basisC (ifaceWholeR M (theOuterCM F11 Front M Lw) L)) 0
      (Kraken.Labels.label! "basis_names_ok"))
    (hfacts : @Contract.Meets _ h ConLecheX86.F2.Prove.Env.FactsOk.factsOkC 0 (Kraken.Labels.label! "env_facts_ok"))
    (hflush : @Contract.Meets _ h (flushCR (ifaceWholeMapAtR M (theOuterCM F11 Front M Lw) L)
      (theFlushCMAt M F11 Front Lw L DFA)) 0 (Kraken.Labels.label! "cap_flush")) :
    @Contract.Meets _ (moreCode h E) (@withTbl _ (moreCode h E)
      (@rangeFoldC (moreCode h E) (ifaceWholeMapAtR M (theOuterCM F11 Front M Lw) L) (recordM3R L2)
        (theFlushCMAt M F11 Front Lw L DFA))) 0 (Kraken.Labels.label! "rg_drv_fold") := by
  have hb := basisStable_whole M (theOuterCM F11 Front M Lw) L
  have hbA : BasisStable (ifaceWholeR M (theOuterCM F11 Front M Lw) L) (recordM3R L2) := hb
  have hkind := @declKind_beside h E (armsWhole M (theOuterCM F11 Front M Lw) L)
    (frontHF2 (CW L2) rd room cap preB Prep.prepH (initOf M)) hb k1 hk1 ha (fun _ _ => rfl) (recView_whole M _ L hO)
    hI2 hI3 hI4
  have hstep := @declStep_beside h E (armsWhole M (theOuterCM F11 Front M Lw) L)
    (frontHF2 (CW L2) rd room cap preB Prep.prepH (initOf M)) (recordM3R L2) hb hbA k3 hk3 (hgate hb hkind) hbasis
    (ConLecheX86.F2.Compose.Supply.CallsXFacts.factsC_of_factsOkCM (theOuterCM F11 Front M Lw) M L hfacts
      (fun _ _ h => h.2.2.1.envDec) (fun _ _ h => h.2.2.2.1.wkOK))
    (factsC_rec (theOuterCM F11 Front M Lw) M L (recordM3R L2) hbA hfacts
      (fun _ _ h => h.2.2.1.envDec) (fun _ _ h => h.2.2.2.1.wkOK))
  exact @drvFold_range (moreCode h E) (ifaceWholeMapAtR M (theOuterCM F11 Front M Lw) L) (recordM3R L2) hb
    (theFlushCMAt M F11 Front Lw L DFA)
    (recFacts_whole M (theOuterCM F11 Front M Lw) L hGb DFA _ _ _ (fun _ _ _ _ h => h.1))
    (memoLift h E (theMemoCMAt M F11 Front Lw L DFA))
    (ConLecheX86.F2.Prove.F9.Cur.CuAt M F11 Front Lw L)
    ⟨fun h => ConLecheX86.F2.Prove.F9.Cur.CuAt.ok M F11 Front Lw L h,
      fun h hc => ConLecheX86.F2.Prove.F9.Cur.CuAt.start M F11 Front Lw L h hc,
      fun _ _ _ _ _ _ _ _ _ hd hl _ _ hc hs hg => ConLecheX86.F2.Prove.F9.Cur.CuAt.step M F11 Front Lw L DFA hd hl hc hs hg,
      fun _ _ _ _ hc hF => ConLecheX86.F2.Prove.F9.Cur.CuAt.flush M F11 Front Lw L DFA hc hF⟩
    (recCur_whole M F11 Front Lw L DFA) (startAt M F11 Front Lw L hOw DFA) (riseAt M F11 Front Lw L hOw DFA) k4
    hk4 hstep (meets_moreCode h E hflush)

end Doppio.Par

#print axioms Doppio.Par.drvFold_whole
