import ConLecheX86.F2.Prove.F7.AsksForm

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Prove.F7 (KnotWords)
open ConLecheX86.F2.Prove.Head

namespace ConLecheX86.F2.Prove.F7.AsksForm

variable [XHost] {W : KView} (hs : W.Stk) (wm : WMem (KView.withEnv W))

structure CntW : Prop where
  rest : ∀ (S B : BitVec 64) (x : KImg (KView.withEnv W)), ∃ F : SepProp, wm.rest0 S B x.kept = (((S + 3768#64) ↦₆₄ (hs.sws x).deepSeen) ∗ F) ∧
    wm.rest0 S B (cnt hs x).kept = (((S + 3768#64) ↦₆₄ ((hs.sws x).deepSeen + 1#64)) ∗ F)
  gen : ∀ x : KImg (KView.withEnv W), wm.gen (cnt hs x).kept = wm.gen x.kept
  walk : ∀ x : KImg (KView.withEnv W), wm.walk (cnt hs x).kept = wm.walk x.kept

variable {wm}

theorem count_Sh (hw : CntW hs wm) {l X : Int64} {nd d : Nat} (hj : CountJump l X) (hd : d ≤ 2 ^ 64)
    (hT : (rangeShF (KView.withEnv W) wm (fun m => m) nd).Meets d X) : (rangeShF (KView.withEnv W) wm asks nd).Meets d l := by
  intro y R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap hd hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := hargs
  obtain ⟨ha, hxc, har⟩ := hacc
  obtain ⟨F, e1, e2⟩ := hw.rest y.S y.B y.x
  have h1' : t.regs.r14.toBitVec = y.S := h1
  have hW : WrOK (t.regs.r14.toBitVec + 3768#64) 8 := by
    rw [h1']; exact WrOK.within ha.1.1 (by rw [show y.S + 3768#64 - y.S = 3768#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]; decide)
  let G : SepProp := StoreCells2 y.B y.S y.x.img ∗ (KView.withEnv W).T.cells y.S y.x.tv ∗ (KView.withEnv W).envCells y.S y.B y.x.env ∗
    ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs
  let N : SepProp := ((y.S + 4020#64) ↦₃₂ (2#32 : BitVec 32)) ∗ ((y.S + 3640#64) ↦₃₂ (wm.gen y.x.kept - 65536#32)) ∗ ((y.S + 3644#64) ↦₃₂ (0#32 : BitVec 32))
  refine hj t (hs.sws y.x).deepSeen ((t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 d) d ∗
    ((F ∗ G ∗ N) ∗ KnotWords y.S y.lim y.φ y.e ∗ y.a.xcells ∗ memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ R) _ hW ?_ fun s hr hdf' hk hm => ?_
  · rw [h1']
    refine Satisfies.mono (Entails.of_eq ?_) hmem
    show (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 d) d ∗
      ((((StoreCells2 y.B y.S y.x.img ∗ (KView.withEnv W).T.cells y.S y.x.tv ∗ (KView.withEnv W).envCells y.S y.B y.x.env ∗
        ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗ wm.rest0 y.S y.B y.x.kept) ∗ N) ∗ KnotWords y.S y.lim y.φ y.e ∗ y.a.xcells ∗
          memRegion y.lo (t.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ R) = _
    rw [e1]; simp only [G, N]; ac_rfl
  · have er : s.regs.rsp = t.regs.rsp := by rw [hr]
    have hsv : Kraken.X64.SysV.SavedRegs t s := by unfold Kraken.X64.SysV.SavedRegs; rw [hr]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    refine hT.use (x := { y with x := cnt hs y.x, σ := y.σ.asked }) (R := R) (ra := ra) ?_ ?_ ?_ ?_ (fun st hst => Eventually.done _ ?_)
    · refine ConLecheX86.Prove.Kept.Tail.call_of_heap (by unfold Kraken.X64.Stack.EntryAligned at hal ⊢; rw [er]; exact hal) (hdf'.trans hdf) hd ?_
      rw [er]
      refine Satisfies.mono (Entails.of_eq ?_) hm
      show _ = (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (t.regs.rsp.toBitVec - BitVec.ofNat 64 d) d ∗
        ((((StoreCells2 y.B y.S y.x.img ∗ (KView.withEnv W).T.cells y.S y.x.tv ∗ (KView.withEnv W).envCells y.S y.B y.x.env ∗
          ConLecheX86.Prove.Store.pointsToWords32 (y.S + 8192#64) y.x.hs ∗ wm.rest0 y.S y.B (cnt hs y.x).kept) ∗
            ((y.S + 4020#64) ↦₃₂ (2#32 : BitVec 32)) ∗ ((y.S + 3640#64) ↦₃₂ (wm.gen (cnt hs y.x).kept - 65536#32)) ∗ ((y.S + 3644#64) ↦₃₂ (0#32 : BitVec 32))) ∗ KnotWords y.S y.lim y.φ y.e ∗ y.a.xcells ∗
              memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat)) ∗ R)
      rw [er, h1', e2, hw.gen]; simp only [G, N]; ac_rfl
    · refine ⟨?_, ?_, ?_, krep_cnt hs h4, h5, h6, ?_, h8, ?_, h10, h11, h12, h13, ?_, h15⟩
      · show s.regs.r14.toBitVec = y.S; rw [hr]; exact h1
      · show s.regs.r15.toBitVec = y.B; rw [hr]; exact h2
      · show ConLecheX86.Prove.F7.RangeA.regs y.σ.asked y.a.toRangeA s.noMem
        have h3' : ConLecheX86.Prove.F7.RangeA.regs y.σ y.a.toRangeA t.noMem := h3
        unfold ConLecheX86.Prove.F7.RangeA.regs at h3' ⊢
        rw [show s.noMem.regs = t.noMem.regs from hr]; exact h3'
      · show y.lo.toNat + nd ≤ s.regs.rsp.toBitVec.toNat; rw [er]; exact h7
      · show wm.gen (cnt hs y.x).kept ≠ 0#32; rw [hw.gen]; exact h9
      · show TabTrue (hsOf y.a.all) y.a.all.length y.σ.store (wm.gen (cnt hs y.x).kept) (wm.walk (cnt hs y.x).kept)
        rw [hw.gen, hw.walk]; exact h14
    · exact ⟨hs.kacc_setSws _ ha, hxc, by show StackArea y.lo s.regs.rsp.toBitVec; rw [er]; exact har⟩
    · show StackAt d s.regs.rsp.toBitVec; rw [er]; exact hstk
    · refine ConLecheX86.Prove.Kept.Tail.outcome_tail (F := emp) (R := R) (by rw [emp_sepConj]; exact hst) er hsv hk ?_ (fun _ h => h) fun a s' he => ends_of hr hk a s' he
      intro s'
      rw [sepConj_emp]
      refine sepExists_elim fun v => sepExists_elim fun σ' => sepExists_elim fun x' => sepExists_elim fun g => sepExists_elim fun φ' => pure_elim fun h => ?_
      obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := h
      refine Entails.sepExists_right v (Entails.sepExists_right σ' (Entails.sepExists_right x' (Entails.sepExists_right g (Entails.sepExists_right φ'
        (entails_trans (Entails.of_eq ?_) (pure_intro ⟨g1, g2, g3, kgeom_cnt hs g4, g5, g6, g7, g8.trans (hw.gen _), g9⟩))))))
      show KSet wm y.S y.B x' g (wm.old x'.kept) ∗ KnotWords y.S y.lim φ' y.e ∗ y.a.xcells ∗ memRegion y.lo (s.regs.rsp.toBitVec.toNat - y.lo.toNat) = _
      rw [er]

end ConLecheX86.F2.Prove.F7.AsksForm
