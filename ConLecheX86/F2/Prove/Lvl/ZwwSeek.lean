import ConLecheX86.F2.Prove.Lvl.ZwwGoC

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLeche ConLecheX86.Model.Store ConLecheX86.Link
open ConLecheX86.Prove.Lvl.Zeroness (split8 split24 any_of tagNe)
open ConLecheX86.F2.Prove.Lvl.Zeroness (lnode kids_units)

namespace ConLecheX86.F2.Prove.Lvl.Zww

open ConLecheX86.Prove.Lvl.Zww (hasZ allZ allZ_param hasW allW view_of_decodeL)

/-- One word more: the count goes up by one and the new last word is a node with the answer `true`. -/
theorem klist_push {st : Store} {m : Level} {ks : List (BitVec 32)} (hk : KList st m ks) {c w : BitVec 32}
    (hc : c.toNat = (ks.getD 0 0#32).toNat + 1) (hc' : c.toNat < 65536)
    (hw : ∀ l, st.decodeL w.toNat = some l → allW m l = true) :
    KList st m ((ks.set 0 c).set c.toNat w) := by
  obtain ⟨hl, hcnt, hall⟩ := hk
  have h0 : ((ks.set 0 c).set c.toNat w).getD 0 0#32 = c := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by lia), List.getElem?_set_self (by lia)]; rfl
  refine ⟨by simp [hl], by rw [h0]; exact hc', fun i hi1 hi2 l hd => ?_⟩
  rw [h0] at hi2
  by_cases hi : i = c.toNat
  · subst hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by rw [List.length_set]; lia)] at hd
    exact hw l hd
  · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by lia), List.getElem?_set_ne (by lia),
      ← List.getD_eq_getElem?_getD] at hd
    exact hall i hi1 (by lia) l hd

/-- Words with the list's property and the counter's bound are the cells of the search. -/
theorem scells_intro {x : Args} {L : BitVec 64} {ks : List (BitVec 32)} {i : Nat} (h : KList x.st x.m ks)
    (hi : i ≤ (ks.getD 0 0#32).toNat) : X86WP.Heap.pointsToWords32 L ks ⊢ SCells x L i :=
  entails_trans (pure_intro ⟨h, hi⟩)
    (sepExists_intro (P := fun ks => ⌜KList x.st x.m ks ∧ i ≤ (ks.getD 0 0#32).toNat⌝ ∗
      X86WP.Heap.pointsToWords32 L ks) ks)

/-- Words with the list's property are the list's cells. -/
theorem lcells_intro {x : Args} {L : BitVec 64} {ks : List (BitVec 32)} (h : KList x.st x.m ks) :
    X86WP.Heap.pointsToWords32 L ks ⊢ LCells x L :=
  entails_trans (pure_intro h)
    (sepExists_intro (P := fun ks => ⌜KList x.st x.m ks⌝ ∗ X86WP.Heap.pointsToWords32 L ks) ks)

variable [XHost]

set_option maxHeartbeats 4000000 in
theorem go_seek {k : Nat} (hk : XInfixAt goCode k) (n : Nat)
    (hhas : hasC.Meets 0 (Kraken.Labels.label! "lvl_zww_has")) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (gcuts (n + 1) x R ra t).Region ((goBelow (n + 1)).Outcome 0 x R ra t) .seek := by
  xenter hk
  obtain ⟨⟨⟨hsp, hal, h12, h13, h14, h15, hdf, hkept, hS, hB, ⟨hwf, har, hdl, hdm, hlim⟩, hP, hun, hrB, hrS, hsa,
    hr40, hw40, hlo32, hbp, h, lh, hbx, hhu, hdh, hI, q, hq⟩, hrL, hwL⟩, hcx⟩ := hpre
  subst hq
  obtain ⟨ps, hps⟩ : ∃ ps, Level.zeronessOf x.m = .ifAllZero ps := by
    rcases e : Level.zeronessOf x.m with _ | ps
    · exact absurd e hP
    · exact ⟨ps, rfl⟩
  have hcap := hwf.cap_le
  have hlenc := har.len
  have hvlt : x.v < 2 ^ 32 := by
    obtain ⟨ent, hent⟩ := view_of_decodeL hdm
    have := (lnode hwf har hent).1
    lia
  have hh : h < 2 ^ 32 := by
    obtain ⟨ent, hent⟩ := view_of_decodeL hdh
    have := (lnode hwf har hent).1
    lia
  have hsN : s.regs.rsp.toBitVec.toNat + 24 = t.regs.rsp.toBitVec.toNat := by
    have := hsa.2.1; rw [hsp] at hlo32 this ⊢
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hlo32 this ⊢; lia
  have hbx32 : (BitVec.setWidth 32 s.regs.rbx.toBitVec).toNat = h := by
    simp only [BitVec.toNat_setWidth, hbx]; lia
  simp only [SCells, GoFrame, Cells]
  refine wpS_openL (fun ks hks => ?_)
  obtain ⟨hK, hci⟩ := hks
  have hl := hK.1
  have hcnt := hK.2.1
  rw [← hS, ← hB]
  rw [← hS] at hrS
  rw [← hB] at hrB
  rw [← h12] at hrL hwL ⊢
  rw [show 262144 = 4 * ks.length by lia] at hrL hwL
  rw [split8 (r := s.regs.rsp.toBitVec) (by lia)]
  xrun hk
  ·
    have hne : s.regs.rcx.toBitVec.toNat ≠ 0 := by
      intro e
      have h1 := ‹(BitVec.setWidth 32 s.regs.rcx.toBitVec == 0#32) = false›
      rw [show s.regs.rcx.toBitVec = 0#64 from BitVec.eq_of_toNat_eq e] at h1
      exact absurd h1 (by decide)
    have hdec : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec - 1#32)).toNat =
        s.regs.rcx.toBitVec.toNat - 1 := by
      simp only [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat]; lia
    xcut .seek
    · refine ⟨⟨⟨hsp, hal, h12, h13, h14, h15, hdf, hkept, hS, hB, ⟨hwf, har, hdl, hdm, hlim⟩, hP, hun, hB ▸ hrB,
        hS ▸ hrS, hsa, hr40, hw40, hlo32, hbp, h, .param q, hbx, hhu, hdh, hI, q, rfl⟩, ?_, ?_⟩, ?_⟩
      · rw [← h12, show 262144 = 4 * ks.length by lia]; exact hrL
      · rw [← h12, show 262144 = 4 * ks.length by lia]; exact hwL
      · rw [hdec]; lia
    · refine SepProp.Satisfies.mono (sepConj_mono_left (scells_intro hK (i := _) ?_)) ?_
      · rw [hdec]; lia
      · simp only [GoFrame, Cells, split8 (r := s.regs.rsp.toBitVec) (lo := x.lo) (by lia)]
        rw [← h12, ← hS, ← hB]
        xsep hm
    · show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rcx.toBitVec - 1#32)).toNat < s.regs.rcx.toBitVec.toNat
      rw [hdec]; lia
  ·
    xcallHe hhas with (⟨x.S, x.B, x.st, x.us, x.lo, x.lim, x.v, x.m, h, .param q⟩ : Args) (frame := F)
    case hd => decide
    case hmem =>
      simp only [hasC, walkC, Cells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      rw [memRegion_zero, ← hS, ← hB]
      xent
    case hal => exact hal
    case hdf => exact hdf
    case hargs =>
      simp only [hasC, walkC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨hS, hB, ?_, ?_, ⟨hwf, har, hdm, hdh, hlim⟩, ⟨q, rfl⟩, hP⟩
      · simp only [BitVec.toNat_setWidth, hbp]; lia
      · simp only [BitVec.toNat_setWidth, hbx]; lia
    case hacc =>
      simp only [hasC, walkC, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      refine ⟨hB ▸ hrB, hS ▸ hrS, ?_⟩
      have h32 := StackArea.below (n := 32) hsa (by lia)
      rw [hsp, show s.regs.rsp.toBitVec + 24#64 - BitVec.ofNat 64 32 = s.regs.rsp.toBitVec - 8#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
        at h32
      exact h32
    case hstk =>
      show StackAt 0 (s.regs.rsp.toBitVec - 8#64)
      exact ⟨hr40.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia),
        hw40.within (by simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; lia)⟩
    case hend =>
      intro ra' a' s' hends hm'
      exact Runs.done (Or.inl (Or.inr ⟨ConLecheX86.Prove.Exit.GiveUpAt.trans hends h14 h15 hkept,
        any_of (by xent) hm'⟩))
    case hret =>
      intro s' hres
      simp only [hasC, walkC, afterCall, MachineData.noMem, hasR] at hres
      simp only [hasC, walkC, Cells, sepConj_assoc]
      rw [← hS, ← hB]
      have hval : hasW (.param q) x.m = allW x.m x.l := by
        rw [hI, allW_eq hps, allZ_param]
        simp only [hasW, hasZ, hps]
      have hrax : s'.regs.rax.toBitVec = BitVec.ofNat 64 (allR x) := by rw [hres, hval]; rfl
      have hc1 : (ks.getD 0 0#32 + 1#32).toNat = (ks.getD 0 0#32).toNat + 1 := by
        rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; lia
      have hret : ∀ {st : MachineData} {ks' : List (BitVec 32)}, KList x.st x.m ks' →
          st.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 32#64 → st.df = false →
          Kraken.X64.SysV.SavedRegs t st → Kept t st → st.regs.rax.toBitVec = s'.regs.rax.toBitVec →
          st.dmem ⊨ (memRegion (s.regs.rsp.toBitVec - 8#64) 8 ∗ X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec x.us ∗
            (s.regs.r14.toBitVec + 56#64) ↦₆₄ x.lim ∗
            memRegion x.lo ((s.regs.rsp.toBitVec - 8#64).toNat - x.lo.toNat) ∗
            X86WP.Heap.pointsToWords32 s.regs.r12.toBitVec ks' ∗
            (s.regs.rsp.toBitVec + 24#64) ↦₆₄ ra.toBitVec ∗ (s.regs.rsp.toBitVec + 16#64) ↦₆₄ t.regs.rbx.toBitVec ∗
            (s.regs.rsp.toBitVec + 8#64) ↦₆₄ t.regs.rbp.toBitVec ∗ memRegion s.regs.rsp.toBitVec 8 ∗ R) →
          (goBelow (n + 1)).Outcome 0 x R ra t ⟨st, ra⟩ := by
        intro st ks' hK' e1 e2 e3 e4 e5 hm'
        refine go_ret s.regs.rsp.toBitVec hsp e1 e2 e3 e4 (e5.trans hrax) hlo32 ?_
        have hm2 := SepProp.Satisfies.mono (sepConj_mono_left (lcells_intro (L := s.regs.r12.toBitVec) hK'))
          (show st.dmem ⊨ X86WP.Heap.pointsToWords32 s.regs.r12.toBitVec ks' ∗ _ by xsep hm')
        rw [split8 (r := s.regs.rsp.toBitVec) (lo := x.lo) (by lia), ← h12, ← hS, ← hB]
        xsep hm2
      xrun hk
      ·
        have hlt : (ks.getD 0 0#32 + 1#32).toNat < 65536 := by
          have h1 := ‹(ks.getD 0 0#32 + 1#32).ult 65536#32 = true›
          simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at h1
          exact h1
        have hi64 : (BitVec.setWidth 64 (ks.getD 0 0#32 + 1#32)).toNat = (ks.getD 0 0#32 + 1#32).toNat := by
          simp only [BitVec.toNat_setWidth]; lia
        have hl' : (ks.set 0 (ks.getD 0 0#32 + 1#32)).length = 65536 := by rw [List.length_set]; exact hl
        have hwL' : WrOK s.regs.r12.toBitVec (4 * (ks.set 0 (ks.getD 0 0#32 + 1#32)).length) := by
          rw [List.length_set]; exact hwL
        have hyes : allW x.m (.param q) = true := by
          have h1 := ‹(BitVec.setWidth 32 s'.regs.rax.toBitVec == 0#32) = false›
          rw [hrax, allR] at h1
          rw [← hI]
          cases e : allW x.m x.l
          · rw [e] at h1; exact absurd h1 (by decide)
          · rfl
        have hK' := klist_push hK hc1 hlt (w := BitVec.setWidth 32 s.regs.rbx.toBitVec) (fun l hd => by
          rw [hbx32, hdh] at hd
          rw [← Option.some.inj hd]; exact hyes)
        rw [← hi64] at hK'
        xrun hk
        xend
        exact hret hK' rfl rfl ⟨rfl, rfl, h12, h13, h14, h15⟩ hkept rfl (by xsep hm)
      · xend
        exact hret hK rfl rfl ⟨rfl, rfl, h12, h13, h14, h15⟩ hkept rfl (by xsep hm)
      · xend
        exact hret hK rfl rfl ⟨rfl, rfl, h12, h13, h14, h15⟩ hkept rfl (by xsep hm)
  ·
    have hne : s.regs.rcx.toBitVec.toNat ≠ 0 := by
      intro e
      have h1 := ‹(BitVec.setWidth 32 s.regs.rcx.toBitVec == 0#32) = false›
      rw [show s.regs.rcx.toBitVec = 0#64 from BitVec.eq_of_toNat_eq e] at h1
      exact absurd h1 (by decide)
    have hyes : allW x.m (.param q) = true := by
      refine hK.2.2 s.regs.rcx.toBitVec.toNat (by lia) hci _ ?_
      rw [‹ks.getD s.regs.rcx.toBitVec.toNat 0#32 = BitVec.setWidth 32 s.regs.rbx.toBitVec›, hbx32]
      exact hdh
    xend
    refine go_ret s.regs.rsp.toBitVec hsp rfl hdf ⟨rfl, rfl, h12, h13, h14, h15⟩ hkept ?_ hlo32 ?_
    · show (BitVec.ofNat 64 1 : BitVec 64) = BitVec.ofNat 64 (allW x.m x.l).toNat
      rw [hI, hyes]; rfl
    · have hm2 := SepProp.Satisfies.mono (sepConj_mono_left (lcells_intro (L := s.regs.r12.toBitVec) hK)) hm
      rw [split8 (r := s.regs.rsp.toBitVec) (lo := x.lo) (by lia), ← h12, ← hS, ← hB]
      xsep hm2

end ConLecheX86.F2.Prove.Lvl.Zww
