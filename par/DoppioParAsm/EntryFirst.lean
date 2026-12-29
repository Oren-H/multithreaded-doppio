import DoppioParAsm.EntryHead

/-!
# The first try of `rg_cl_fold`

The entry (`EntryHead.lean`), and then the loop over the first `min(number of records, hi)` records with `lo` in the counter
(`CutFold.lean`). `first_try` says where a run from the label comes: back to the caller with 3 at a guard; back to the caller
with 0, and then the worker's fold from `lo` over the first `hi` records has come to its end (`RangeEnd`); or to one of the
three exits that give up, with the saved registers, the copy of the state block and the flag as they were.
-/

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model (WM)
open ConLecheX86.Check (CallArgs bytesOf textImage SliceOk)
open ConLecheX86.F2.Entries
open ConLecheX86.F2.Compose.B (RO2)
open ConLecheX86.F2.Compose.C (PartsF2)
open ConLecheX86.Prove.F9.ClCheck (padOf Wof Lof BootOK wr_from)
open ConLecheX86.Prove.F9.ArmX (withTbl)
open ConLecheX86.Prove.F9.PinsC (NatOpTblCells)
open ConLecheX86.Prove.Exit (Saved ExitCells ExitPost rejectCode declineCode)
open ConLecheX86.F2.Again (Flag codeMark GoUp GoRegsAt OutRegs outTail_ok exhaustedCode leaveCode exhausted_off)

namespace Doppio.Par.EntryR

/-! ## The returns -/

section Ends

variable [XHost] {R F : SepProp} {ra : Int64} {t : MachineData} {w : Saved}

/-- The return with 0. -/
theorem back_returned (hw : w.Of t) (hF : F ⊢ anyHeap ∗ R) {st : MachineState} (h : OutRegs w ra.toBitVec st.pc st.data)
    (hm : st.data.dmem ⊨ (w.ersp ↦₆₄ ra.toBitVec) ∗ (anyHeap ∗ F)) : Returned 0#64 R ra t st := by
  obtain ⟨hpc, hax, hsp, hbx, hbp, h12, h13, h14, h15, hdf⟩ := h
  obtain ⟨wsp, wbx, wbp, w12, w13, w14, w15⟩ := hw
  rw [Int64.ofBitVec_toBitVec] at hpc
  refine ⟨hpc, ⟨by rw [hsp, wsp]; rfl, hdf, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩, Kept.intro, hax⟩
  · exact ConLecheX86.Prove.Exit.u64_eq (hbx.trans wbx)
  · exact ConLecheX86.Prove.Exit.u64_eq (hbp.trans wbp)
  · exact ConLecheX86.Prove.Exit.u64_eq (h12.trans w12)
  · exact ConLecheX86.Prove.Exit.u64_eq (h13.trans w13)
  · exact ConLecheX86.Prove.Exit.u64_eq (h14.trans w14)
  · exact ConLecheX86.Prove.Exit.u64_eq (h15.trans w15)
  · apply sysv_ret_mem (by omega)
    rw [memRegion_zero, emp_sepConj]
    rw [wsp] at hm
    refine Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _) ?_) hm
    refine entails_trans (sepConj_mono_right hF) ?_
    rw [← sepConj_assoc]
    exact sepConj_mono_left (entails_anyHeap _)

/-- The return of one of the exits, with 1, 2 or 3. -/
theorem exit_returned (hw : w.Of t) (hF : F ⊢ anyHeap ∗ R) {S : BitVec 64} {s : MachineData} (hdf : s.df = false) {st : MachineState}
    (h : ∃ v : BitVec 64, (v = 1#64 ∨ v = 2#64 ∨ v = 3#64) ∧ ExitPost v S w ra.toBitVec F s st) : ∃ v : BitVec 64, (v = 1#64 ∨ v = 2#64 ∨ v = 3#64) ∧ Returned v R ra t st := by
  obtain ⟨v, hv, hp⟩ := h
  obtain ⟨hpc, hret, hk, hax⟩ := ConLecheX86.Prove.Exit.ExitPost.ret hp hw hdf Kept.intro (Q := anyHeap ∗ R) (by
    refine entails_trans (sepConj_mono_right hF) ?_
    rw [← sepConj_assoc]
    exact sepConj_mono_left (entails_anyHeap _))
  rw [Int64.ofBitVec_toBitVec] at hpc hret
  exact ⟨v, hv, hpc, hret, hk, hax⟩

/-- `cl_decline` and `cl_reject` leave, whatever the flag. -/
theorem leave_other {kr kd : Nat} (hkr : XInfixAt rejectCode kr) (hkd : XInfixAt declineCode kd) {a : Int64} {s : MachineData} {S : BitVec 64} {ra : BitVec 64}
    (ha : a = Kraken.Labels.label! "cl_decline" ∨ a = Kraken.Labels.label! "cl_reject") (h14 : s.regs.r14.toBitVec = S) (hrS : RdOK S 56) (hrR : RdOK w.ersp 8)
    (hm : s.dmem ⊨ ExitCells S w ∗ (w.ersp ↦₆₄ ra) ∗ F) : Runs a s (fun st => ∃ v : BitVec 64, (v = 1#64 ∨ v = 2#64 ∨ v = 3#64) ∧ ExitPost v S w ra F s st) := by
  rcases ha with rfl | rfl
  · exact ((ConLecheX86.Prove.Exit.cuts "cl_decline" S w ra F s).runs_label (fun .entry => ConLecheX86.Prove.Exit.r_decline hkd S w ra F s) .entry rfl
      ⟨h14, rfl, ConLecheX86.Prove.Exit.kept_refl s, hrS, hrR⟩ hm).mono fun st hp => ⟨2#64, Or.inr (Or.inl rfl), hp⟩
  · exact ((ConLecheX86.Prove.Exit.cuts "cl_reject" S w ra F s).runs_label (fun .entry => ConLecheX86.Prove.Exit.r_reject hkr S w ra F s) .entry rfl
      ⟨h14, rfl, ConLecheX86.Prove.Exit.kept_refl s, hrS, hrR⟩ hm).mono fun st hp => ⟨1#64, Or.inl rfl, hp⟩

end Ends

variable [XHost] [ConLecheX86.F2.Flush.Tiers.SecondRun] {code ro : Program} {k0 k1 : Nat}

omit [ConLecheX86.F2.Flush.Tiers.SecondRun] in
/-- The frame holds what an exit needs: the saved registers, the return cell, the flag. -/
theorem frame_exits {x : CallArgs} {w : Saved} {ra v : BitVec 64} {hE : Heap} {ws : List (BitVec 64)} {R : SepProp} {top B : BitVec 64}
    (hw : (BlockWords x w top B).holds hE) :
    FirstFrame code ro k0 k1 x w ra v hE ws R ⊢ ExitCells (Wof x) w ∗ ((w.ersp ↦₆₄ ra) ∗ (Flag (Wof x) v ∗ (anyHeap ∗ R))) := by
  unfold FirstFrame
  refine entails_trans (sepConj_mono_left (exactly_of hw)) ?_
  unfold BlockWords
  generalize Flag (Wof x) v = G
  generalize ((Wof x + 57737216#64) ↦₆₄* ws) = C
  refine entails_trans (Entails.of_eq (by ac_rfl : _ = ExitCells (Wof x) w ∗ ((w.ersp ↦₆₄ ra) ∗ (G ∗ ((((Wof x + 1216#64) ↦₆₄ top) ∗ ((Wof x + 2144#64) ↦₆₄ B) ∗
    ((Wof x + 4088#64) ↦₆₄ 0#64) ∗ ((Wof x + 512#64) ↦₆₄ Wof x) ∗ ((Wof x + 1208#64) ↦₆₄ BitVec.ofNat 64 (Lof x)) ∗ ((Wof x + 1408#64) ↦₆₄ x.inp) ∗ ((Wof x + 520#64) ↦₆₄ BitVec.ofNat 64 x.b.size) ∗
    C ∗ RO2 code ro k0 k1 x) ∗ R))))) ?_
  exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left (entails_anyHeap _))))

/-- **From the entry of `cap_tiers` to the end of the first try**, at any host whose parts read the lowered heap as the cut view. -/
theorem from_first (hlab : ConLecheX86.F2.Flush.Tiers.tiersLab = "cap_tiers") {P : PartsF2 code ro k0 k1} {x : CallArgs} {n : Nat} {T : CutTiers P n} (H : CutOK P T x)
    {rec : (P.M x).I.P.Rec → WM (P.M x).I.P.St Unit} (hfold : (withTbl (rangeFoldC (P.M x).I rec (P.L x))).Meets 0 (Kraken.Labels.label! "rg_drv_fold")) {lo : BitVec 64} {hT hE : Heap}
    (hview : exactly hT ⊢ CutView (P.M x).I (P.E x) n x.b x.pb (Wof x) (P.B x) (P.lo x) (P.top x - 8#64) ∗ (P.TierIn x ∗ (CntCell (Wof x) lo ∗ anyHeap)))
    {w : Saved} {top B : BitVec 64} (hw : (BlockWords x w top B).holds hE) {ra v : BitVec 64} {ws : List (BitVec 64)} {R : SepProp} (hrR : RdOK w.ersp 8)
    {k : Nat} (hk : XInfixAt rest k) {s : MachineData} (hs : GoRegsAt P x s)
    (hm : s.dmem ⊨ (exactly hT ∗ ((P.top x - 8#64) ↦₆₄ (Host.addrOf k).toBitVec) ∗ NatOpTblCells) ∗ FirstFrame code ro k0 k1 x w ra v hE ws R) :
    Runs (Kraken.Labels.label! "cap_tiers") s (CutEnd P x rec lo.toNat n w ra (Flag (Wof x) v ∗ (anyHeap ∗ R)) (FirstFrame code ro k0 k1 x w ra v hE ws R)) := by
  rw [← hlab]
  refine cutFold_runs (X := fun S => CntCell S lo) outTail_ok (l := "rg_drv_fold") hk P H (foldAny_range hfold lo) (frame_exits hw) hrR hs (Satisfies.mono (sepConj_mono_left ?_) hm)
  refine entails_trans (sepConj_mono_left hview) ?_
  unfold CutMemAt
  exact Entails.of_eq (by ac_rfl)

/-- What the walk needs to know of the parts, from the access facts of the call. -/
theorem cutOK_of (P : PartsF2 code ro k0 k1) {n : Nat} (T : CutTiers P n) {x : CallArgs} (hb : BootOK x) (hel : P.ElOK x) (hs : SliceOk x.work x.wlen) (hw : WrOK x.work x.wlen)
    (htblR : RdOK ConLecheX86.Prove.F9.PinsC.tblAddr (4 * ConLecheX86.Prove.F9.PinsC.natOpWords.length)) : CutOK P T x := by
  have hstk := P.stk x hb hel hs hw
  have hb' : (padOf x.work).toNat + 2097152 ≤ x.wlen := hb
  have hwF : WrOK (Wof x) (Lof x) := wr_from x.work hw (by lia)
  exact ⟨hb, hel, hs, hstk.1, hstk.2.1, hstk.2.2.1, hstk.2.2.2, fun e h14 h15 hsp => T.acc x e h14 h15 hsp hel hb hs hwF, htblR,
    RdOK.of_wr (hwF.within (by rw [BitVec.sub_self, BitVec.toNat_zero]; show 0 + 56 ≤ x.wlen - (padOf x.work).toNat; lia))⟩

/-- **The first try.** Where a run from the label comes. The hypotheses:
`hk`, `hmark`: the texts of `rg_cl_fold` and `cl_mark` stand in the program;
`hlab`: the parts `P` are those of the first run (at `firstRun` it is `rfl`);
`hI`, `htbl`: what the memory that `cl_parse` leaves says (the release's `fr_entry` has the same two);
`hfree`: the view leaves the word at 2560 alone (`LoFree`);
`T`: the call of `cap_tiers` at the cut view (`cutTiers_of` makes it from the release's);
`hfold`: the loop's contract (`drvFold_beside` proves it);
`htblR`: the read-only table may be read;
`hcall`, `hg`: the call as the start code makes it. -/
theorem first_try (hlab : ConLecheX86.F2.Flush.Tiers.tiersLab = "cap_tiers") {k : Nat} (hk : XInfixAt EntryR.code k) {km : Nat} (hmark : XInfixAt codeMark km)
    (P : PartsF2 code ro k0 k1) (Inv : CallArgs → List (BitVec 8) → Prop)
    (hI : ∀ x w s, CallAccFold code ro k0 k1 x s → Inv x w → pointsToBytes x.work w ∗ pointsToBytesRO x.pins (bytesOf x.pb) ∗ textImage code ro k0 k1 ⊢ JAgain P x ∗ anyHeap)
    (htbl : ∀ a, RO2 code ro k0 k1 a ⊢ NatOpTblCells ∗ RO2 code ro k0 k1 a) {x : CallArgs} (hfree : LoFree P x) {lo hi : BitVec 64} (T : CutTiers P hi.toNat)
    {rec : (P.M x).I.P.Rec → WM (P.M x).I.P.St Unit} (hfold : (withTbl (rangeFoldC (P.M x).I rec (P.L x))).Meets 0 (Kraken.Labels.label! "rg_drv_fold"))
    (htblR : RdOK ConLecheX86.Prove.F9.PinsC.tblAddr (4 * ConLecheX86.Prove.F9.PinsC.natOpWords.length))
    {R : SepProp} {ra : Int64} {t : MachineData} (hcall : Kraken.X64.SysV.Call 0 (Satisfies (callPreFold code ro k0 k1 Inv x ∗ R)) ra t)
    (hg : GivenAt code ro k0 k1 x lo hi t) :
    Runs (Kraken.Labels.label! "rg_cl_fold") t fun st => Returned 3#64 R ra t st ∨ (Returned 0#64 R ra t st ∧ RangeEnd P x rec lo.toNat hi.toNat) ∨
      ∃ (hT hE : Heap) (ws : List (BitVec 64)), Marked P x lo hi (savedOf t) hT hE ws ∧
        GoUp x (P.B x) (FirstFrame code ro k0 k1 x (savedOf t) ra.toBitVec (ws.getD 273 0#64) hE ws R) st.pc st.data := by
  have hmem := sysv_call_heap (by decide : 0 ≤ 2 ^ 64) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  have H1 := (ecuts code ro k0 k1 Inv x lo hi R ra t).runs_label (fun | .entry => er_entry hk P Inv hI htbl hmark x hfree lo hi R ra t)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, hg, hal⟩ hmem
  refine eventually_trans _ _ _ _ H1 ?_
  rintro ⟨d, pc⟩ (hout | ⟨hpc, hregs, kg, hkg, hT, hE, ws, hM, hm⟩)
  · exact Eventually.done _ (Or.inl hout)
  dsimp only at hpc hregs hm
  subst hpc
  have hs := hg.call.2.2.2.2.2.2.2.2.1
  refine Runs.mono (from_first hlab (cutOK_of P T hM.boot hM.low.el hs hg.acc.2.2.1 htblR) hfold hM.low.view hM.words hg.acc.2.2.2.1 hkg hregs hm) ?_
  rintro st (⟨h1, h2, h3⟩ | hu)
  · exact Or.inr (Or.inl ⟨back_returned ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (by rw [← sepConj_assoc]; exact sepConj_mono_left (entails_anyHeap _)) h1 h3, h2⟩)
  · exact Or.inr (Or.inr ⟨hT, hE, ws, hM, hu⟩)

end Doppio.Par.EntryR

#print axioms Doppio.Par.EntryR.first_try
